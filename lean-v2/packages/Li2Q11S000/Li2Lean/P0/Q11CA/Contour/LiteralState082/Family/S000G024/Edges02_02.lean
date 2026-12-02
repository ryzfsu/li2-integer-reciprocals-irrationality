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
def q11EdgeS000G024082P02U : Rat := ((9530851763777536281221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082P02LogArgument : Rat := ((90883440061451281868670325953860981997250841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082P02AtanArgument : Rat := ((9530851763777536281221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082P02U_exact : q11EdgeS000G024082X - pinnedEdge 2 = q11EdgeS000G024082P02U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (16 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (9530851763777536281221 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 2) = N3.frac (9530851763777536281221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P02U = N3.frac (9530851763777536281221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9530851763777536281221 : Int) * 5001765973888747645000 = (9530851763777536281221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 2) = q11EdgeS000G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P02LogArgument_exact : q11EdgeS000G024082P02U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P02LogArgument := by
  have hBridge1 : q11EdgeS000G024082P02U = N3.frac (9530851763777536281221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9530851763777536281221 : Int) * (9530851763777536281221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (90837135343101374242947825953860981997250841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082P02U * q11EdgeS000G024082P02U) = N3.frac (90837135343101374242947825953860981997250841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02U ^ 2) = (q11EdgeS000G024082P02U * q11EdgeS000G024082P02U) := pow_two q11EdgeS000G024082P02U
  have hBridge8 : (q11EdgeS000G024082P02U ^ 2) = N3.frac (90837135343101374242947825953860981997250841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90837135343101374242947825953860981997250841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P02U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P02LogArgument = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 = (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P02U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P02AtanArgument_exact : q11EdgeS000G024082P02U / q11EdgeS000G024082Y = q11EdgeS000G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P02U = N3.frac (9530851763777536281221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9530851763777536281221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (9530851763777536281221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P02U / q11EdgeS000G024082Y) = N3.frac (9530851763777536281221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P02AtanArgument = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9530851763777536281221 : Int) * 215185311650000000000 = (9530851763777536281221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P02U / q11EdgeS000G024082Y) = q11EdgeS000G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P02LogK : Int := 2
def q11EdgeS000G024082P02LogDown : Rat := ((998568488279 : Rat) / 1099511627776)
def q11EdgeS000G024082P02LogUp : Rat := ((124821061035 : Rat) / 137438953472)
def q11EdgeS000G024082P02LogY : Rat := ((-100943139497 : Rat) / 2098080116055)
theorem q11EdgeS000G024082P02LogK_exact : logRed q11EdgeS000G024082P02LogArgument = q11EdgeS000G024082P02LogK := by
  have hBridge1 : q11EdgeS000G024082P02LogArgument = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1149627131751216700834862445016431620710761 : Int) * 90883440061451281868670325953860981997250841 + (-4176332102500666721776221070091392594145537 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P02LogArgument.num = (90883440061451281868670325953860981997250841 : Int) ∧ q11EdgeS000G024082P02LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (1149627131751216700834862445016431620710761) (-4176332102500666721776221070091392594145537) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90883440061451281868670325953860981997250841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90883440061451281868670325953860981997250841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90883440061451281868670325953860981997250841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90883440061451281868670325953860981997250841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P02LogArgument / pow2z (2 : Int)) = N3.frac (90883440061451281868670325953860981997250841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100070651430205008753918558185972184100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100070651430205008753918558185972184099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90883440061451281868670325953860981997250841 : Int) * 3 ≤ (4 : Int) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127632285536466189409663254882305790408247477 rfl
  have hBridge42 : (q11EdgeS000G024082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100070651430205008753918558185972184100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100070651430205008753918558185972184099999999 rfl
  have hInt45 : (2 : Int) * 100070651430205008753918558185972184100000000 ≤ (90883440061451281868670325953860981997250841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72509017323943828098173861489638577791752523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90883440061451281868670325953860981997250841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G024082P02LogDown_exact : rdn (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK) = q11EdgeS000G024082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogArgument = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90883440061451281868670325953860981997250841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK) = N3.frac (90883440061451281868670325953860981997250841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998568488279 : Int) * 100070651430205008753918558185972184100000000 ≤ (90883440061451281868670325953860981997250841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94263525889088980988643767130223580994959616 rfl
  have hInt18 : (90883440061451281868670325953860981997250841 : Int) * 1099511627776 < ((998568488279 : Int)+1) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5807125541116027765274791055748603105040383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK)) = N3.frac (998568488279) 1099511627776 := root129_rdn_cert (998568488279 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P02LogDown = N3.frac (998568488279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998568488279 : Int) * 1099511627776 = (998568488279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK)) = q11EdgeS000G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P02LogUp_exact : rup (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK) = q11EdgeS000G024082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogArgument = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90883440061451281868670325953860981997250841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (90883440061451281868670325953860981997250841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK) = N3.frac (90883440061451281868670325953860981997250841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998568488280 : Int)-1) * 100070651430205008753918558185972184100000000 < (90883440061451281868670325953860981997250841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94263525889088980988643767130223580994959615 rfl
  have hInt18 : (90883440061451281868670325953860981997250841 : Int) * 1099511627776 ≤ (998568488280 : Int) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5807125541116027765274791055748603105040384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK)) = N3.frac (998568488280) 1099511627776 := root129_rup_cert (998568488280 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P02LogUp = N3.frac (124821061035) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998568488280 : Int) * 137438953472 = (124821061035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P02LogArgument / pow2z q11EdgeS000G024082P02LogK)) = q11EdgeS000G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P02LogY_exact : logCoordinate q11EdgeS000G024082P02LogDown = q11EdgeS000G024082P02LogY := by
  have hBridge1 : q11EdgeS000G024082P02LogDown = N3.frac (998568488279) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998568488279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100943139497 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P02LogDown - (1 : Rat)) = N3.frac (-100943139497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998568488279 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098080116055 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P02LogDown + (1 : Rat)) = N3.frac (2098080116055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100943139497 : Int) * 1099511627776 * (2098080116055 : Int) = (-100943139497 : Int) * 1099511627776 * (2098080116055 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P02LogDown - (1 : Rat)) / (q11EdgeS000G024082P02LogDown + (1 : Rat))) = N3.frac (-100943139497) (2098080116055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P02LogDown = ((q11EdgeS000G024082P02LogDown - (1 : Rat)) / (q11EdgeS000G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P02LogDown = N3.frac (-100943139497) (2098080116055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt23 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100943139497 : Int) * 2098080116055 = (-100943139497 : Int) * 2098080116055 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P02LogDown = q11EdgeS000G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P02LogH0 : Rat := ((18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524 : Rat) / 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875)
def q11EdgeS000G024082P02LogH1 : Rat := ((1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961 : Rat) / 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875)
def q11EdgeS000G024082P02LogH2 : Rat := ((187963644259583357585679675294371003455676023138981896398250727367355356704 : Rat) / 938264084625182523372091832968244458620460601302454053239514456099662046875)
def q11EdgeS000G024082P02LogH3 : Rat := ((30504617833590461624719937632027684020173934810481 : Rat) / 213147850190703485565213965679121195050299678656875)
def q11EdgeS000G024082P02LogH4 : Rat := ((5390338618215842463234484 : Rat) / 48421341907238984956393275)
def q11EdgeS000G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P02LogP1 : Rat := ((10189517411510801413009 : Rat) / 4401940173385362268763025)
def q11EdgeS000G024082P02LogP2 : Rat := ((103826265079481782704098132882929990994434081 : Rat) / 19377077290063953233201269607192835913663607150625)
def q11EdgeS000G024082P02LogP3 : Rat := ((1057939535799515526630772874361934391143458558617264864629106359729 : Rat) / 85296734965925683942917439360749496238223691027495823021774041463605640625)
def q11EdgeS000G024082P02LogP4 : Rat := ((10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561 : Rat) / 375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625)
def q11EdgeS000G024082P02LogP5 : Rat := ((109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049 : Rat) / 1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625)
def q11EdgeS000G024082P02LogP6 : Rat := ((1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441 : Rat) / 7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625)
theorem q11EdgeS000G024082P02LogH6_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 6 0 = q11EdgeS000G024082P02LogH6 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P02LogH5_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 5 1 = q11EdgeS000G024082P02LogH5 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4401940173385362268763025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH6)) = q11EdgeS000G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 5 0 q11EdgeS000G024082P02LogH6 q11EdgeS000G024082P02LogH5 q11EdgeS000G024082P02LogH6_exact hBridge32
theorem q11EdgeS000G024082P02LogH4_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 4 2 = q11EdgeS000G024082P02LogH4 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH4 = N3.frac (5390338618215842463234484) (48421341907238984956393275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (1 : Int) * (48421341907238984956393275 : Int) = (10189517411510801413009 : Int) * 4401940173385362268763025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH5) = N3.frac (10189517411510801413009) (48421341907238984956393275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48421341907238984956393275 + (10189517411510801413009 : Int) * 9) * (48421341907238984956393275 : Int) = (5390338618215842463234484 : Int) * 9 * 48421341907238984956393275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH5)) = N3.frac (5390338618215842463234484) (48421341907238984956393275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5390338618215842463234484 : Int) * 48421341907238984956393275 = (5390338618215842463234484 : Int) * 48421341907238984956393275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH5)) = q11EdgeS000G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 4 1 q11EdgeS000G024082P02LogH5 q11EdgeS000G024082P02LogH4 q11EdgeS000G024082P02LogH5_exact hBridge32
theorem q11EdgeS000G024082P02LogH3_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 3 3 = q11EdgeS000G024082P02LogH3 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH3 = N3.frac (30504617833590461624719937632027684020173934810481) (213147850190703485565213965679121195050299678656875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH4 = N3.frac (5390338618215842463234484) (48421341907238984956393275) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48421341907238984956393275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (5390338618215842463234484 : Int) * (213147850190703485565213965679121195050299678656875 : Int) = (54924949204249401117942535010370441559695002356 : Int) * 4401940173385362268763025 * 48421341907238984956393275 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH4) = N3.frac (54924949204249401117942535010370441559695002356) (213147850190703485565213965679121195050299678656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213147850190703485565213965679121195050299678656875 + (54924949204249401117942535010370441559695002356 : Int) * 7) * (213147850190703485565213965679121195050299678656875 : Int) = (30504617833590461624719937632027684020173934810481 : Int) * 7 * 213147850190703485565213965679121195050299678656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH4)) = N3.frac (30504617833590461624719937632027684020173934810481) (213147850190703485565213965679121195050299678656875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30504617833590461624719937632027684020173934810481 : Int) * 213147850190703485565213965679121195050299678656875 = (30504617833590461624719937632027684020173934810481 : Int) * 213147850190703485565213965679121195050299678656875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH4)) = q11EdgeS000G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 3 2 q11EdgeS000G024082P02LogH4 q11EdgeS000G024082P02LogH3 q11EdgeS000G024082P02LogH4_exact hBridge32
theorem q11EdgeS000G024082P02LogH2_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 2 4 = q11EdgeS000G024082P02LogH2 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH2 = N3.frac (187963644259583357585679675294371003455676023138981896398250727367355356704) (938264084625182523372091832968244458620460601302454053239514456099662046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH3 = N3.frac (30504617833590461624719937632027684020173934810481) (213147850190703485565213965679121195050299678656875) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213147850190703485565213965679121195050299678656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (30504617833590461624719937632027684020173934810481 : Int) * (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) = (310827334546852911261308700722111731583902878491085750347836147422947329 : Int) * 4401940173385362268763025 * 213147850190703485565213965679121195050299678656875 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH3) = N3.frac (310827334546852911261308700722111731583902878491085750347836147422947329) (938264084625182523372091832968244458620460601302454053239514456099662046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 938264084625182523372091832968244458620460601302454053239514456099662046875 + (310827334546852911261308700722111731583902878491085750347836147422947329 : Int) * 5) * (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) = (187963644259583357585679675294371003455676023138981896398250727367355356704 : Int) * 5 * 938264084625182523372091832968244458620460601302454053239514456099662046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH3)) = N3.frac (187963644259583357585679675294371003455676023138981896398250727367355356704) (938264084625182523372091832968244458620460601302454053239514456099662046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187963644259583357585679675294371003455676023138981896398250727367355356704 : Int) * 938264084625182523372091832968244458620460601302454053239514456099662046875 = (187963644259583357585679675294371003455676023138981896398250727367355356704 : Int) * 938264084625182523372091832968244458620460601302454053239514456099662046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH3)) = q11EdgeS000G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 2 3 q11EdgeS000G024082P02LogH3 q11EdgeS000G024082P02LogH2 q11EdgeS000G024082P02LogH3_exact hBridge32
theorem q11EdgeS000G024082P02LogH1_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 1 5 = q11EdgeS000G024082P02LogH1 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH1 = N3.frac (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961) (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH2 = N3.frac (187963644259583357585679675294371003455676023138981896398250727367355356704) (938264084625182523372091832968244458620460601302454053239514456099662046875) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (938264084625182523372091832968244458620460601302454053239514456099662046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (187963644259583357585679675294371003455676023138981896398250727367355356704 : Int) * (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) = (1915258825914046920807238166325205586929169021138931440684487708722978519494630716167828420962336 : Int) * 4401940173385362268763025 * 938264084625182523372091832968244458620460601302454053239514456099662046875 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH2) = N3.frac (1915258825914046920807238166325205586929169021138931440684487708722978519494630716167828420962336) (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 + (1915258825914046920807238166325205586929169021138931440684487708722978519494630716167828420962336 : Int) * 3) * (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) = (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961 : Int) * 3 * 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH2)) = N3.frac (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961) (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961 : Int) * 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 = (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961 : Int) * 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH2)) = q11EdgeS000G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 1 4 q11EdgeS000G024082P02LogH2 q11EdgeS000G024082P02LogH1 q11EdgeS000G024082P02LogH2_exact hBridge32
theorem q11EdgeS000G024082P02LogH0_exact : hsum (q11EdgeS000G024082P02LogY ^ 2) 0 6 = q11EdgeS000G024082P02LogH0 := by
  have hBridge1 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt2 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge6 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge8 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P02LogH0 = N3.frac (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524) (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P02LogH1 = N3.frac (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961) (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875) := rfl
  have hInt19 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10189517411510801413009 : Int) * (1378642714611325438067189133792952981333246471701144330441729112225497744471796073268740143693227961 : Int) * (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) = (14047703944784617295630854430612368999821764051064850442114144365919166669098590471527795228770558310189271513303147944649 : Int) * 4401940173385362268763025 * 4130182367356234173439145686879883327238951908040016197003133873550324297856904327657716945816796875 := rfl
  have hBridge23 : ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH1) = N3.frac (14047703944784617295630854430612368999821764051064850442114144365919166669098590471527795228770558310189271513303147944649) (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 + (14047703944784617295630854430612368999821764051064850442114144365919166669098590471527795228770558310189271513303147944649 : Int) * 1) * (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) = (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524 : Int) * 1 * 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH1)) = N3.frac (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524) (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524 : Int) * 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 = (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524 : Int) * 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P02LogY ^ 2) * q11EdgeS000G024082P02LogH1)) = q11EdgeS000G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 0 5 q11EdgeS000G024082P02LogH1 q11EdgeS000G024082P02LogH0 q11EdgeS000G024082P02LogH1_exact hBridge32
theorem q11EdgeS000G024082P02LogP0_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P02LogP0 := by
  have hBridge1 : q11EdgeS000G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P02LogP1_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P02LogP1 := by
  have hBridge1 : q11EdgeS000G024082P02LogP1 = N3.frac (10189517411510801413009) (4401940173385362268763025) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10189517411510801413009 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 1 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP0 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10189517411510801413009 : Int) * 4401940173385362268763025 = (10189517411510801413009 : Int) * 4401940173385362268763025 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP0 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 0 q11EdgeS000G024082P02LogP0 q11EdgeS000G024082P02LogP1 q11EdgeS000G024082P02LogP0_exact hBridge19
theorem q11EdgeS000G024082P02LogP2_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P02LogP2 := by
  have hBridge1 : q11EdgeS000G024082P02LogP2 = N3.frac (103826265079481782704098132882929990994434081) (19377077290063953233201269607192835913663607150625) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP1 = N3.frac (10189517411510801413009) (4401940173385362268763025) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19377077290063953233201269607192835913663607150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10189517411510801413009 : Int) * (10189517411510801413009 : Int) * (19377077290063953233201269607192835913663607150625 : Int) = (103826265079481782704098132882929990994434081 : Int) * 4401940173385362268763025 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP1 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (103826265079481782704098132882929990994434081) (19377077290063953233201269607192835913663607150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19377077290063953233201269607192835913663607150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19377077290063953233201269607192835913663607150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103826265079481782704098132882929990994434081 : Int) * 19377077290063953233201269607192835913663607150625 = (103826265079481782704098132882929990994434081 : Int) * 19377077290063953233201269607192835913663607150625 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP1 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 1 q11EdgeS000G024082P02LogP1 q11EdgeS000G024082P02LogP2 q11EdgeS000G024082P02LogP1_exact hBridge19
theorem q11EdgeS000G024082P02LogP3_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P02LogP3 := by
  have hBridge1 : q11EdgeS000G024082P02LogP3 = N3.frac (1057939535799515526630772874361934391143458558617264864629106359729) (85296734965925683942917439360749496238223691027495823021774041463605640625) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP2 = N3.frac (103826265079481782704098132882929990994434081) (19377077290063953233201269607192835913663607150625) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (19377077290063953233201269607192835913663607150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85296734965925683942917439360749496238223691027495823021774041463605640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103826265079481782704098132882929990994434081 : Int) * (10189517411510801413009 : Int) * (85296734965925683942917439360749496238223691027495823021774041463605640625 : Int) = (1057939535799515526630772874361934391143458558617264864629106359729 : Int) * 19377077290063953233201269607192835913663607150625 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP2 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (1057939535799515526630772874361934391143458558617264864629106359729) (85296734965925683942917439360749496238223691027495823021774041463605640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85296734965925683942917439360749496238223691027495823021774041463605640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85296734965925683942917439360749496238223691027495823021774041463605640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1057939535799515526630772874361934391143458558617264864629106359729 : Int) * 85296734965925683942917439360749496238223691027495823021774041463605640625 = (1057939535799515526630772874361934391143458558617264864629106359729 : Int) * 85296734965925683942917439360749496238223691027495823021774041463605640625 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP2 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 2 q11EdgeS000G024082P02LogP2 q11EdgeS000G024082P02LogP3 q11EdgeS000G024082P02LogP2_exact hBridge19
theorem q11EdgeS000G024082P02LogP4_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P02LogP4 := by
  have hBridge1 : q11EdgeS000G024082P02LogP4 = N3.frac (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561) (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP3 = N3.frac (1057939535799515526630772874361934391143458558617264864629106359729) (85296734965925683942917439360749496238223691027495823021774041463605640625) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (85296734965925683942917439360749496238223691027495823021774041463605640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057939535799515526630772874361934391143458558617264864629106359729 : Int) * (10189517411510801413009 : Int) * (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 : Int) = (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561 : Int) * 85296734965925683942917439360749496238223691027495823021774041463605640625 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP3 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561) (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561 : Int) * 375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 = (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561 : Int) * 375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP3 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 3 q11EdgeS000G024082P02LogP3 q11EdgeS000G024082P02LogP4 q11EdgeS000G024082P02LogP3_exact hBridge19
theorem q11EdgeS000G024082P02LogP5_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P02LogP5 := by
  have hBridge1 : q11EdgeS000G024082P02LogP5 = N3.frac (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049) (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP4 = N3.frac (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561) (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10779893320354818273733572443238079547441779698066215150305770655904831374877521454314561 : Int) * (10189517411510801413009 : Int) * (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 : Int) = (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049 : Int) * 375471124305112197585376880625443938839904718912728745182103079413665845259718575241610631437890625 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP4 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049) (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049 : Int) * 1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 = (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049 : Int) * 1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP4 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 4 q11EdgeS000G024082P02LogP4 q11EdgeS000G024082P02LogP5 q11EdgeS000G024082P02LogP4_exact hBridge19
theorem q11EdgeS000G024082P02LogP6_exact : (q11EdgeS000G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P02LogP6 := by
  have hBridge1 : q11EdgeS000G024082P02LogP6 = N3.frac (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441) (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625) := rfl
  have hBridge2 : q11EdgeS000G024082P02LogP5 = N3.frac (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049) (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625) := rfl
  have hBridge3 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hInt4 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge8 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge10 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge9.trans hBridge8
  have hInt11 : (1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109841910681984406238072722261068743720868490222500826625846544155735960222776449446981574523497161398363524049 : Int) * (10189517411510801413009 : Int) * (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 : Int) = (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441 : Int) * 1652801426024842496140605903249440233253900126791641877286409687358579135931965397523403600526479983345125709438833994140625 * 4401940173385362268763025 := rfl
  have hBridge15 : (q11EdgeS000G024082P02LogP5 * (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441) (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441 : Int) * 7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 = (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441 : Int) * 7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 := rfl
  have hBridge19 : (q11EdgeS000G024082P02LogP5 * (q11EdgeS000G024082P02LogY ^ 2)) = q11EdgeS000G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02LogY ^ 2) 5 q11EdgeS000G024082P02LogP5 q11EdgeS000G024082P02LogP6 q11EdgeS000G024082P02LogP5_exact hBridge19
def q11EdgeS000G024082P02LogPositive : QI := ⟨((709182645497 : Rat) / 549755813888), ((354591322749 : Rat) / 274877906944)⟩
theorem q11EdgeS000G024082P02LogPositive_exact : logPos q11EdgeS000G024082P02LogArgument q11EdgeS000G024082P02LogK = q11EdgeS000G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P02LogArgument q11EdgeS000G024082P02LogK q11EdgeS000G024082P02LogDown q11EdgeS000G024082P02LogUp q11EdgeS000G024082P02LogY q11EdgeS000G024082P02LogH0 q11EdgeS000G024082P02LogP6 q11EdgeS000G024082P02LogPositive
    q11EdgeS000G024082P02LogDown_exact q11EdgeS000G024082P02LogUp_exact q11EdgeS000G024082P02LogY_exact q11EdgeS000G024082P02LogH0_exact q11EdgeS000G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02LogDown = N3.frac (998568488279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P02LogUp = N3.frac (124821061035) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G024082P02LogY = N3.frac (-100943139497) (2098080116055) := rfl
  have hBridge7 : q11EdgeS000G024082P02LogH0 = N3.frac (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524) (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875) := rfl
  have hBridge8 : q11EdgeS000G024082P02LogP6 = N3.frac (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441) (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998568488279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998568488278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098080116055 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098080116054 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100943139497 : Int) * 1 < (0 : Int) * 2098080116055 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100943139496 rfl
  have hBridge16 : q11EdgeS000G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P02LogY) = N3.frac (100943139497) (2098080116055) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100943139497) (2098080116055))
  have hInt18 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100943139497 : Int) * (18194863390218052074842295790174454934792723158759125500592620705310289661920717963228967401020050375106572075340477083491524 : Int) * (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) = (-1836646633327639175838416148223315846448721892595124882828050868024947098012740002316615372912432485108349881242578572009416622949123428 : Int) * 2098080116055 * 18180815686273267457546664935743842565792901394708060650150506560944370495251619372757439605791279816796382803827173935546875 := rfl
  have hBridge22 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0) = N3.frac (-1836646633327639175838416148223315846448721892595124882828050868024947098012740002316615372912432485108349881242578572009416622949123428) (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1836646633327639175838416148223315846448721892595124882828050868024947098012740002316615372912432485108349881242578572009416622949123428 : Int) * (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) = (-3673293266655278351676832296446631692897443785190249765656101736049894196025480004633230745824864970216699762485157144018833245898246856 : Int) * 1 * 38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) = N3.frac (-3673293266655278351676832296446631692897443785190249765656101736049894196025480004633230745824864970216699762485157144018833245898246856) (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15264651112289430177151102815503312152243183341790261904908117110187655375523612736765340785743506898160689344500134934183645217134273193252707262106361083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100943139497 : Int) * (1119236061407694394577305020109838672195539528846559557952273667335204806724333509834887703806014599574292221119087335563473952953441 : Int) * (15264651112289430177151102815503312152243183341790261904908117110187655375523612736765340785743506898160689344500134934183645217134273193252707262106361083984375 : Int) = (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 2098080116055 * 7275532995847369187106626918822792785910912154397998086940654851240160820772682014981187341331984480990825136844125904512036418530221269316650390625 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) = N3.frac (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177) (15264651112289430177151102815503312152243183341790261904908117110187655375523612736765340785743506898160689344500134934183645217134273193252707262106361083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098080116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100943139497 : Int) * (-100943139497 : Int) * (4401940173385362268763025 : Int) = (10189517411510801413009 : Int) * 2098080116055 * 2098080116055 := rfl
  have hBridge37 : (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) = N3.frac (10189517411510801413009) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P02LogY ^ 2) = (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogY) := pow_two q11EdgeS000G024082P02LogY
  have hBridge39 : (q11EdgeS000G024082P02LogY ^ 2) = N3.frac (10189517411510801413009) (4401940173385362268763025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4401940173385362268763025 - (10189517411510801413009 : Int) * 1) * (4401940173385362268763025 : Int) = (4391750655973851467350016 : Int) * 1 * 4401940173385362268763025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2)) = N3.frac (4391750655973851467350016) (4401940173385362268763025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15264651112289430177151102815503312152243183341790261904908117110187655375523612736765340785743506898160689344500134934183645217134273193252707262106361083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4401940173385362268763025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15229316822825497844814598248708977339398277423679182965637536976408273286572068369802882275774262773475207455081911999383492870411076069165934785331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4391750655973851467350016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 4401940173385362268763025 * (15229316822825497844814598248708977339398277423679182965637536976408273286572068369802882275774262773475207455081911999383492870411076069165934785331200000000000 : Int) = (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 15264651112289430177151102815503312152243183341790261904908117110187655375523612736765340785743506898160689344500134934183645217134273193252707262106361083984375 * (4391750655973851467350016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))) = N3.frac (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177) (15229316822825497844814598248708977339398277423679182965637536976408273286572068369802882275774262773475207455081911999383492870411076069165934785331200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15229316822825497844814598248708977339398277423679182965637536976408273286572068369802882275774262773475207455081911999383492870411076069165934785331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * (7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 : Int) = (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 1 * 15229316822825497844814598248708977339398277423679182965637536976408273286572068369802882275774262773475207455081911999383492870411076069165934785331200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2)))) = N3.frac (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177) (7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G024082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G024082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((124821061035 : Int) * 1099511627776 - (998568488279 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998568488279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998568488279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998568488279 : Int) = (1 : Int) * 1099511627776 * (998568488279 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) / q11EdgeS000G024082P02LogDown) = N3.frac (1) (998568488279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3673293266655278351676832296446631692897443785190249765656101736049894196025480004633230745824864970216699762485157144018833245898246856 : Int) * 7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 - (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125) * (16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000 : Int) = (-1613218811341765288346566629683466400033509878169326974850377287013168457489528490329855661481484658383170074053770377785301328675572947667257333075467872505159 : Int) * 38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 * 7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) = N3.frac (-1613218811341765288346566629683466400033509878169326974850377287013168457489528490329855661481484658383170074053770377785301328675572947667257333075467872505159) (16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1613218811341765288346566629683466400033509878169326974850377287013168457489528490329855661481484658383170074053770377785301328675572947667257333075467872505159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000) * (817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000 : Int) = (1055191837273859290820524038943295338254778314854377672256133482288093945044419243565025902653858452085019028930773707062673741937259878662696002706685856006071775635381 : Int) * 16752248505108047629296058073579875073338105166047101262201290674049100615229275206783170503351689050822728200590103199321842157452183676082528263864320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogK : Rat) * L2.lo)) = N3.frac (1055191837273859290820524038943295338254778314854377672256133482288093945044419243565025902653858452085019028930773707062673741937259878662696002706685856006071775635381) (817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3673293266655278351676832296446631692897443785190249765656101736049894196025480004633230745824864970216699762485157144018833245898246856 : Int) * 7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 + (112979201876749753460961860995265835349599601921535916966895016470137351064239321107614690922620549552446376491466002363109800330905210009159177 : Int) * 38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125) * (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) = (-2688698018902941318730130619974251953002202498332752394353548053758556338585760036209184964714119641464216690872253911702074610375270916640226461820906387007967 : Int) * 38144807885030781457773561553963640328190419531304259251711753558603203779076435400021615193483221808131133971357923388854858589892578125 * 7614658411412748922407299124354488669699138711839591482818768488204136643286034184901441137887131386737603727540955999691746435205538034582967392665600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) = N3.frac (-2688698018902941318730130619974251953002202498332752394353548053758556338585760036209184964714119641464216690872253911702074610375270916640226461820906387007967) (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998568488279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2688698018902941318730130619974251953002202498332752394353548053758556338585760036209184964714119641464216690872253911702074610375270916640226461820906387007967 : Int) * 998568488279 + (1 : Int) * 27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000) * (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) = (-2688698018874980878857548623717917335086858835504774229660646261039775340006045923411837653929718657579569070607185161658532955904340978117040405424106387007967 : Int) * 27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 * 998568488279 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) / q11EdgeS000G024082P02LogDown)) = N3.frac (-2688698018874980878857548623717917335086858835504774229660646261039775340006045923411837653929718657579569070607185161658532955904340978117040405424106387007967) (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2688698018874980878857548623717917335086858835504774229660646261039775340006045923411837653929718657579569070607185161658532955904340978117040405424106387007967 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000) * (272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000 : Int) = (351730612424892822868975818196966481472946721699727814371846996386418643400390781670614937446372609260256912193984508130458744244941908890099135897930252907827047876633 : Int) * 27920414175180079382160096789299791788896841943411835437002151123415167692048792011305284172252815084704547000983505332203070262420306126804213773107200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) / q11EdgeS000G024082P02LogDown)) + ((q11EdgeS000G024082P02LogK : Rat) * L2.hi)) = N3.frac (351730612424892822868975818196966481472946721699727814371846996386418643400390781670614937446372609260256912193984508130458744244941908890099135897930252907827047876633) (272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418365290994 : Int) * 817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000 ≤ (1055191837273859290820524038943295338254778314854377672256133482288093945044419243565025902653858452085019028930773707062673741937259878662696002706685856006071775635381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162661060759108339685234254863250593289037240154990570086237408223531903053155950062473918998169964950083185321693886784561661783116411671498873815924168348419967942656 rfl
  have hInt115 : (1055191837273859290820524038943295338254778314854377672256133482288093945044419243565025902653858452085019028930773707062673741937259878662696002706685856006071775635381 : Int) * 1099511627776 < ((1418365290994 : Int)+1) * 817980884038478888149221585624017337565337166310893616318422396193803740977991953456209497233969191934703525419438632779386824094344906058717200384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655319823279370548463987330760766744276299926155903046232184987970271837924836003393735578235799226984620340097744745994825162311228494387218326568075831651580032057343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogK : Rat) * L2.lo))) = N3.frac (1418365290994) 1099511627776 := root129_rdn_cert (1418365290994 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418365290996 : Int)-1) * 272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000 < (351730612424892822868975818196966481472946721699727814371846996386418643400390781670614937446372609260256912193984508130458744244941908890099135897930252907827047876633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81791892695663143613170877369464510110812426809903758864344674767627084267828027247777475255231126831924739287420985620820293024132908123032516640274701917434264158207 rfl
  have hInt119 : (351730612424892822868975818196966481472946721699727814371846996386418643400390781670614937446372609260256912193984508130458744244941908890099135897930252907827047876633 : Int) * 1099511627776 ≤ (1418365290996 : Int) * 272660294679492962716407195208005779188445722103631205439474132064601246992663984485403165744656397311567841806479544259795608031448302019572400128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190868401983829819103236317838541269077633295293727446575129457296974162724835957237625690489425270479643102519058558638975315007315393896539883487725298082565735841792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) / q11EdgeS000G024082P02LogDown)) + ((q11EdgeS000G024082P02LogK : Rat) * L2.hi))) = N3.frac (1418365290996) 1099511627776 := root129_rup_cert (1418365290996 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P02LogPositive.lo = N3.frac (709182645497) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G024082P02LogPositive.hi = N3.frac (354591322749) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418365290994 : Int) * 549755813888 = (709182645497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogK : Rat) * L2.lo))) = q11EdgeS000G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418365290996 : Int) * 274877906944 = (354591322749 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P02LogY * q11EdgeS000G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P02LogY) * q11EdgeS000G024082P02LogP6) / ((1 : Rat) - (q11EdgeS000G024082P02LogY ^ 2))))) + ((q11EdgeS000G024082P02LogUp - q11EdgeS000G024082P02LogDown) / q11EdgeS000G024082P02LogDown)) + ((q11EdgeS000G024082P02LogK : Rat) * L2.hi))) = q11EdgeS000G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P02LogValue : QI := ⟨((709182645497 : Rat) / 549755813888), ((354591322749 : Rat) / 274877906944)⟩
theorem q11EdgeS000G024082P02LogValue_exact : logI q11EdgeS000G024082P02LogArgument = q11EdgeS000G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P02LogArgument q11EdgeS000G024082P02LogK q11EdgeS000G024082P02LogPositive q11EdgeS000G024082P02LogValue q11EdgeS000G024082P02LogK_exact q11EdgeS000G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02LogArgument = N3.frac (90883440061451281868670325953860981997250841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (90883440061451281868670325953860981997250841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90883440061451281868670325953860981997250840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P02LogPositive.lo = N3.frac (709182645497) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G024082P02LogPositive.hi = N3.frac (354591322749) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G024082P02LogValue.lo = N3.frac (709182645497) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G024082P02LogValue.hi = N3.frac (354591322749) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (709182645497 : Int) * 549755813888 = (709182645497 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G024082P02LogPositive.lo = q11EdgeS000G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354591322749 : Int) * 274877906944 = (354591322749 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G024082P02LogPositive.hi = q11EdgeS000G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P02AtanMagnitude : Rat := ((9530851763777536281221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082P02AtanReduced : Rat := ((215185311650000000000 : Rat) / 9530851763777536281221)
def q11EdgeS000G024082P02AtanRatio : Rat := ((215185311650000000000 : Rat) / 9530851763777536281221)
def q11EdgeS000G024082P02AtanDown : Rat := ((24824512871 : Rat) / 1099511627776)
def q11EdgeS000G024082P02AtanUp : Rat := ((3103064109 : Rat) / 137438953472)
def q11EdgeS000G024082P02AtanIndex : Nat := 0
theorem q11EdgeS000G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P02AtanArgument = q11EdgeS000G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P02AtanArgument = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (9530851763777536281221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530851763777536281221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P02AtanMagnitude = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530851763777536281221 : Int) * 215185311650000000000 = (9530851763777536281221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P02AtanArgument = q11EdgeS000G024082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P02AtanMagnitude = q11EdgeS000G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P02AtanMagnitude = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (9530851763777536281221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9315666452127536281220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (9530851763777536281221 : Int) = (215185311650000000000 : Int) * 1 * (9530851763777536281221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P02AtanMagnitude) = N3.frac (215185311650000000000) (9530851763777536281221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P02AtanReduced = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hInt14 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 9530851763777536281221 = (215185311650000000000 : Int) * 9530851763777536281221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P02AtanMagnitude) = q11EdgeS000G024082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P02AtanIndex_exact : atIdx q11EdgeS000G024082P02AtanReduced = q11EdgeS000G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P02AtanReduced = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9530851763777536281221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530851763777536281220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 9530851763777536281221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7809369270577536281220 rfl
  have hBridge13 : q11EdgeS000G024082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P02AtanIndex]
theorem q11EdgeS000G024082P02AtanRatio_exact : (q11EdgeS000G024082P02AtanReduced - (q11EdgeS000G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P02AtanReduced * ((q11EdgeS000G024082P02AtanIndex : Rat) / 4)) = q11EdgeS000G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P02AtanReduced = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 9530851763777536281221) * (9530851763777536281221 : Int) = (215185311650000000000 : Int) * 9530851763777536281221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P02AtanReduced - ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (9530851763777536281221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9530851763777536281221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P02AtanReduced * ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P02AtanReduced * ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (9530851763777536281221 : Int) = (215185311650000000000 : Int) * 9530851763777536281221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P02AtanReduced - ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P02AtanReduced * ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (9530851763777536281221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P02AtanRatio = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hInt35 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9530851763777536281221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 9530851763777536281221 = (215185311650000000000 : Int) * 9530851763777536281221 := rfl
  have hBridge38 : ((q11EdgeS000G024082P02AtanReduced - ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P02AtanReduced * ((q11EdgeS000G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P02AtanDown_exact : rdn q11EdgeS000G024082P02AtanRatio = q11EdgeS000G024082P02AtanDown := by
  have hBridge1 : q11EdgeS000G024082P02AtanRatio = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hInt2 : 0 < (9530851763777536281221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24824512871 : Int) * 9530851763777536281221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4288855396559809904509 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((24824512871 : Int)+1) * 9530851763777536281221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5241996367217726376711 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P02AtanRatio) = N3.frac (24824512871) 1099511627776 := root129_rdn_cert (24824512871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24824512871 : Int) * 1099511627776 = (24824512871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P02AtanRatio) = q11EdgeS000G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P02AtanUp_exact : rup q11EdgeS000G024082P02AtanRatio = q11EdgeS000G024082P02AtanUp := by
  have hBridge1 : q11EdgeS000G024082P02AtanRatio = N3.frac (215185311650000000000) (9530851763777536281221) := rfl
  have hInt2 : 0 < (9530851763777536281221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24824512872 : Int)-1) * 9530851763777536281221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4288855396559809904508 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (24824512872 : Int) * 9530851763777536281221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5241996367217726376712 rfl
  have hBridge5 : (rup q11EdgeS000G024082P02AtanRatio) = N3.frac (24824512872) 1099511627776 := root129_rup_cert (24824512872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P02AtanUp = N3.frac (3103064109) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24824512872 : Int) * 137438953472 = (3103064109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P02AtanRatio) = q11EdgeS000G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P02AtanH0 : Rat := ((8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G024082P02AtanH1 : Rat := ((2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G024082P02AtanH2 : Rat := ((1223979365978887752627538132731751501614083926344995070075391678173692414293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G024082P02AtanH3 : Rat := ((144631320380681994375336568326486847954342614579295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G024082P02AtanH4 : Rat := ((13292637707807378919804167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P02AtanP1 : Rat := ((616256439282444662641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P02AtanP2 : Rat := ((379771998957077405107172978252388301094881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P02AtanP3 : Rat := ((234036939816464809644636764459660419969718209644037794977040721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P02AtanP4 : Rat := ((144226771191854401672410131531719803592577597680457628272707969180796309783364404161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P02AtanP5 : Rat := ((88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P02AtanP6 : Rat := ((54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P02AtanH6_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 6 0 = q11EdgeS000G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P02AtanH5_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 5 1 = q11EdgeS000G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-616256439282444662641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH6)) = q11EdgeS000G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 5 0 q11EdgeS000G024082P02AtanH6 q11EdgeS000G024082P02AtanH5 q11EdgeS000G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f819ed9be1d78dc9 : q11EdgeS000G024082P02AtanH4 = N3.frac (13292637707807378919804167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanH4_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 4 2 = q11EdgeS000G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH4 = N3.frac (13292637707807378919804167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f819ed9be1d78dc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-616256439282444662641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-616256439282444662641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH5) = N3.frac (-616256439282444662641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-616256439282444662641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292637707807378919804167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH5)) = N3.frac (13292637707807378919804167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292637707807378919804167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292637707807378919804167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH5)) = q11EdgeS000G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 4 1 q11EdgeS000G024082P02AtanH5 q11EdgeS000G024082P02AtanH4 q11EdgeS000G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d06bb301ebb1ad9 : q11EdgeS000G024082P02AtanH3 = N3.frac (144631320380681994375336568326486847954342614579295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanH3_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 3 3 = q11EdgeS000G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH3 = N3.frac (144631320380681994375336568326486847954342614579295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d06bb301ebb1ad9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH4 = N3.frac (13292637707807378919804167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f819ed9be1d78dc9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-616256439282444662641 : Int) * (13292637707807378919804167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8191673582484932404032873203595855942101025047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH4) = N3.frac (-8191673582484932404032873203595855942101025047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8191673582484932404032873203595855942101025047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144631320380681994375336568326486847954342614579295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH4)) = N3.frac (144631320380681994375336568326486847954342614579295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144631320380681994375336568326486847954342614579295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144631320380681994375336568326486847954342614579295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH4)) = q11EdgeS000G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 3 2 q11EdgeS000G024082P02AtanH4 q11EdgeS000G024082P02AtanH3 q11EdgeS000G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0534f8fd9348e0a9 : q11EdgeS000G024082P02AtanH2 = N3.frac (1223979365978887752627538132731751501614083926344995070075391678173692414293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanH2_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 2 4 = q11EdgeS000G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH2 = N3.frac (1223979365978887752627538132731751501614083926344995070075391678173692414293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0534f8fd9348e0a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH3 = N3.frac (144631320380681994375336568326486847954342614579295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d06bb301ebb1ad9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-616256439282444662641 : Int) * (144631320380681994375336568326486847954342614579295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-89129982506517554737407056618205970872482837961773580576283864418618095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH3) = N3.frac (-89129982506517554737407056618205970872482837961773580576283864418618095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-89129982506517554737407056618205970872482837961773580576283864418618095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223979365978887752627538132731751501614083926344995070075391678173692414293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH3)) = N3.frac (1223979365978887752627538132731751501614083926344995070075391678173692414293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223979365978887752627538132731751501614083926344995070075391678173692414293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223979365978887752627538132731751501614083926344995070075391678173692414293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH3)) = q11EdgeS000G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 2 3 q11EdgeS000G024082P02AtanH3 q11EdgeS000G024082P02AtanH2 q11EdgeS000G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f74f436e898465c : q11EdgeS000G024082P02AtanH1 = N3.frac (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanH1_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 1 5 = q11EdgeS000G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH1 = N3.frac (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f74f436e898465c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH2 = N3.frac (1223979365978887752627538132731751501614083926344995070075391678173692414293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0534f8fd9348e0a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-616256439282444662641 : Int) * (1223979365978887752627538132731751501614083926344995070075391678173692414293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-754285165833333554718411567033270191843380745318940048907989161867805867691224279583287191527813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH2) = N3.frac (-754285165833333554718411567033270191843380745318940048907989161867805867691224279583287191527813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-754285165833333554718411567033270191843380745318940048907989161867805867691224279583287191527813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH2)) = N3.frac (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH2)) = q11EdgeS000G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 1 4 q11EdgeS000G024082P02AtanH2 q11EdgeS000G024082P02AtanH1 q11EdgeS000G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4738bf31bdf414b0 : q11EdgeS000G024082P02AtanH0 = N3.frac (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanH0_exact : hsum (-q11EdgeS000G024082P02AtanDown ^ 2) 0 6 = q11EdgeS000G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge8 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (-616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P02AtanH0 = N3.frac (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4738bf31bdf414b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P02AtanH1 = N3.frac (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f74f436e898465c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-616256439282444662641 : Int) * (2466310741322817811611531659058799422174280342576615009239925067872795977408948610996937923220217467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1519879875611646159330293246423462775512533275682465196334158253934630287635014005087661552195282303426973495817470550347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH1) = N3.frac (-1519879875611646159330293246423462775512533275682465196334158253934630287635014005087661552195282303426973495817470550347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1519879875611646159330293246423462775512533275682465196334158253934630287635014005087661552195282303426973495817470550347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH1)) = N3.frac (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P02AtanDown ^ 2)) * q11EdgeS000G024082P02AtanH1)) = q11EdgeS000G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P02AtanDown ^ 2) 0 5 q11EdgeS000G024082P02AtanH1 q11EdgeS000G024082P02AtanH0 q11EdgeS000G024082P02AtanH1_exact hBridge33
theorem q11EdgeS000G024082P02AtanP0_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3dbfedea9b107765 : q11EdgeS000G024082P02AtanP1 = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP1_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP1 = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dbfedea9b107765
  have hBridge2 : q11EdgeS000G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP0 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (616256439282444662641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (616256439282444662641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP0 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 0 q11EdgeS000G024082P02AtanP0 q11EdgeS000G024082P02AtanP1 q11EdgeS000G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e05a83f67a352f29 : q11EdgeS000G024082P02AtanP2 = N3.frac (379771998957077405107172978252388301094881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP2_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP2 = N3.frac (379771998957077405107172978252388301094881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e05a83f67a352f29
  have hBridge2 : q11EdgeS000G024082P02AtanP1 = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3dbfedea9b107765
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (616256439282444662641 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379771998957077405107172978252388301094881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP1 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (379771998957077405107172978252388301094881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379771998957077405107172978252388301094881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379771998957077405107172978252388301094881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP1 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 1 q11EdgeS000G024082P02AtanP1 q11EdgeS000G024082P02AtanP2 q11EdgeS000G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51fb35c5fbf1617d : q11EdgeS000G024082P02AtanP3 = N3.frac (234036939816464809644636764459660419969718209644037794977040721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP3_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP3 = N3.frac (234036939816464809644636764459660419969718209644037794977040721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51fb35c5fbf1617d
  have hBridge2 : q11EdgeS000G024082P02AtanP2 = N3.frac (379771998957077405107172978252388301094881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e05a83f67a352f29
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379771998957077405107172978252388301094881 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (234036939816464809644636764459660419969718209644037794977040721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP2 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (234036939816464809644636764459660419969718209644037794977040721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234036939816464809644636764459660419969718209644037794977040721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (234036939816464809644636764459660419969718209644037794977040721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP2 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 2 q11EdgeS000G024082P02AtanP2 q11EdgeS000G024082P02AtanP3 q11EdgeS000G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd79de73d5b8621f : q11EdgeS000G024082P02AtanP4 = N3.frac (144226771191854401672410131531719803592577597680457628272707969180796309783364404161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP4_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP4 = N3.frac (144226771191854401672410131531719803592577597680457628272707969180796309783364404161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd79de73d5b8621f
  have hBridge2 : q11EdgeS000G024082P02AtanP3 = N3.frac (234036939816464809644636764459660419969718209644037794977040721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51fb35c5fbf1617d
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234036939816464809644636764459660419969718209644037794977040721 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144226771191854401672410131531719803592577597680457628272707969180796309783364404161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP3 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (144226771191854401672410131531719803592577597680457628272707969180796309783364404161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144226771191854401672410131531719803592577597680457628272707969180796309783364404161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144226771191854401672410131531719803592577597680457628272707969180796309783364404161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP3 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 3 q11EdgeS000G024082P02AtanP3 q11EdgeS000G024082P02AtanP4 q11EdgeS000G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b78345c0f0a37194 : q11EdgeS000G024082P02AtanP5 = N3.frac (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP5_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP5 = N3.frac (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b78345c0f0a37194
  have hBridge2 : q11EdgeS000G024082P02AtanP4 = N3.frac (144226771191854401672410131531719803592577597680457628272707969180796309783364404161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd79de73d5b8621f
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144226771191854401672410131531719803592577597680457628272707969180796309783364404161 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP4 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP4 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 4 q11EdgeS000G024082P02AtanP4 q11EdgeS000G024082P02AtanP5 q11EdgeS000G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa4f150a623c720f : q11EdgeS000G024082P02AtanP6 = N3.frac (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanP6_exact : (q11EdgeS000G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P02AtanP6 = N3.frac (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa4f150a623c720f
  have hBridge2 : q11EdgeS000G024082P02AtanP5 = N3.frac (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b78345c0f0a37194
  have hBridge3 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24824512871 : Int) * (24824512871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616256439282444662641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P02AtanDown ^ 2) = (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanDown) := pow_two q11EdgeS000G024082P02AtanDown
  have hBridge10 : (q11EdgeS000G024082P02AtanDown ^ 2) = N3.frac (616256439282444662641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88880676463896061114199126172814047505608313693977837278195812910259266954219248000114729606221621649201 : Int) * (616256439282444662641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P02AtanP5 * (q11EdgeS000G024082P02AtanDown ^ 2)) = N3.frac (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P02AtanP5 * (q11EdgeS000G024082P02AtanDown ^ 2)) = q11EdgeS000G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P02AtanDown ^ 2) 5 q11EdgeS000G024082P02AtanP5 q11EdgeS000G024082P02AtanP6 q11EdgeS000G024082P02AtanP5_exact hBridge19
def q11EdgeS000G024082P02AtanSeries : QI := ⟨((3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Rat) / (45045 * 2 ^ 520)), ((3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G024082P02AtanShifted : QI := ⟨((3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Rat) / (45045 * 2 ^ 520)), ((3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G024082P02AtanPositive : QI := ⟨((4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G024082P02AtanValue : QI := ⟨((106393033135 : Rat) / 68719476736), ((851144265081 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1656bb6848980c75 : q11EdgeS000G024082P02AtanSeries.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc5bc761732dc1ba : q11EdgeS000G024082P02AtanSeries.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanSeries_exact : atser q11EdgeS000G024082P02AtanRatio = q11EdgeS000G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P02AtanRatio q11EdgeS000G024082P02AtanDown q11EdgeS000G024082P02AtanUp q11EdgeS000G024082P02AtanH0 q11EdgeS000G024082P02AtanP6 q11EdgeS000G024082P02AtanSeries
    q11EdgeS000G024082P02AtanDown_exact q11EdgeS000G024082P02AtanUp_exact q11EdgeS000G024082P02AtanH0_exact q11EdgeS000G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02AtanDown = N3.frac (24824512871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P02AtanUp = N3.frac (3103064109) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G024082P02AtanH0 = N3.frac (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4738bf31bdf414b0
  have hBridge7 : q11EdgeS000G024082P02AtanP6 = N3.frac (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa4f150a623c720f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24824512871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24824512871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24824512871 : Int) * (8945975947695526616998429637744012681776918038877577006761900512159409380000719725386633487563482303621977517389752593997493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (222079495057224023292800603928964110221958329006828488797654453296522750157585996812124068463379284875844510798914539593196402320232403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) = N3.frac (222079495057224023292800603928964110221958329006828488797654453296522750157585996812124068463379284875844510798914539593196402320232403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24824512871 : Int) * (54773289198655571367511717630058774291760469039193005462762874772157412462534460860536989951519127535266116156627518492199841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) = N3.frac (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat)) = N3.frac (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((222079495057224023292800603928964110221958329006828488797654453296522750157585996812124068463379284875844510798914539593196402320232403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) - ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat))) = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((222079495057224023292800603928964110221958329006828488797654453296522750157585996812124068463379284875844510798914539593196402320232403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1359720222699030507308653705550711658892291672912443767563530296002382878114242528913446243023084247501904206940380884762405466008653511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3490209262561548032899540658104613706500661291189199583216994780506347241016769246607997587138319883062367600857994683387180494334955745603246919274348256887679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) + ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat))) = N3.frac (3490209262561548032899540658104613706500661291189199583216994780506347241016769246607997587138319883062367600857994683387180494334955745603246919274348256887679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3103064109 : Int) * 1099511627776 - (24824512871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P02AtanUp - q11EdgeS000G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3490209262561548032899540658104613706500661291189199583216994780506347241016769246607997587138319883062367600857994683387180494334955745603246919274348256887679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) + ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P02AtanUp - q11EdgeS000G024082P02AtanDown)) = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P02AtanSeries.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1656bb6848980c75
  have hBridge52 : q11EdgeS000G024082P02AtanSeries.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc5bc761732dc1ba
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) - ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat))) = q11EdgeS000G024082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanH0) + ((q11EdgeS000G024082P02AtanDown * q11EdgeS000G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P02AtanUp - q11EdgeS000G024082P02AtanDown)) = q11EdgeS000G024082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f62f14edfb525cd : q11EdgeS000G024082P02AtanShifted.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bdd415d3de883ba : q11EdgeS000G024082P02AtanShifted.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanShifted_exact : atanS q11EdgeS000G024082P02AtanReduced = q11EdgeS000G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P02AtanReduced q11EdgeS000G024082P02AtanRatio q11EdgeS000G024082P02AtanIndex q11EdgeS000G024082P02AtanSeries q11EdgeS000G024082P02AtanShifted
    q11EdgeS000G024082P02AtanIndex_exact q11EdgeS000G024082P02AtanRatio_exact q11EdgeS000G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02AtanSeries.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1656bb6848980c75
  have hBridge5 : q11EdgeS000G024082P02AtanSeries.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc5bc761732dc1ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P02AtanSeries.lo) = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P02AtanSeries.hi) = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P02AtanShifted.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f62f14edfb525cd
  have hBridge17 : q11EdgeS000G024082P02AtanShifted.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bdd415d3de883ba
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P02AtanSeries.lo) = q11EdgeS000G024082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P02AtanSeries.hi) = q11EdgeS000G024082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c205e508df3bc481 : q11EdgeS000G024082P02AtanPositive.lo = N3.frac (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ce5df006d3ada65 : q11EdgeS000G024082P02AtanPositive.hi = N3.frac (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P02AtanPositive_exact : atanP q11EdgeS000G024082P02AtanMagnitude = q11EdgeS000G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P02AtanMagnitude q11EdgeS000G024082P02AtanReduced q11EdgeS000G024082P02AtanShifted q11EdgeS000G024082P02AtanPositive
    q11EdgeS000G024082P02AtanReduced_exact q11EdgeS000G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02AtanMagnitude = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (9530851763777536281221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9315666452127536281220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P02AtanShifted.lo = N3.frac (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f62f14edfb525cd
  have hBridge24 : q11EdgeS000G024082P02AtanShifted.hi = N3.frac (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bdd415d3de883ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3490209262702167196348524528167197753716694467431645186553338405996797966263094116583133929496639071474862596698889087499544255663281199667720460085970097865599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P02AtanShifted.hi) = N3.frac (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3490209262561548032890117796961309425085012321009733151420871199213064005707553981656701073792988182336997418393844709551992298180858906071843449394908288056449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P02AtanShifted.lo) = N3.frac (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P02AtanPositive.lo = N3.frac (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c205e508df3bc481
  have hBridge46 : q11EdgeS000G024082P02AtanPositive.hi = N3.frac (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce5df006d3ada65
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P02AtanShifted.hi) = q11EdgeS000G024082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P02AtanShifted.lo) = q11EdgeS000G024082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P02AtanValue_exact : atanI q11EdgeS000G024082P02AtanArgument = q11EdgeS000G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P02AtanArgument q11EdgeS000G024082P02AtanMagnitude q11EdgeS000G024082P02AtanPositive q11EdgeS000G024082P02AtanValue
    q11EdgeS000G024082P02AtanMagnitude_exact q11EdgeS000G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02AtanArgument = N3.frac (9530851763777536281221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (9530851763777536281221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530851763777536281221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P02AtanPositive.lo = N3.frac (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c205e508df3bc481
  have hBridge10 : q11EdgeS000G024082P02AtanPositive.hi = N3.frac (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce5df006d3ada65
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702288530160 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 424144330035425062442021913188725914954066920927234532552154442843514062134054629182725945266020592052437692433552514398238637120654963791731617047551555520112748749737951232 rfl
  have hInt13 : (4565704137037654363481232280562566428566277979957259999028855400156667024314893399892312659695757517304421878781821422114247528889384445515981139907388903404929913176165530557 : Int) * 1099511627776 < ((1702288530160 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2524853268618209148252860684683258161277905898352962536293342750674292875046916677311612080910386463124796121296966353573965189301533186810012053457717282879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P02AtanPositive.lo) = N3.frac (1702288530160) 1099511627776 := root129_rdn_cert (1702288530160 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702288530162 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 424144346445322533381913002078693172349355011291116675628656456837310956829486390442390303143830897446989244543133467366759486956266767995383770550379210425878453218101428223 rfl
  have hInt17 : (4565704137040336461187673563935585582450404289355118913000035772194957466609414238653145729257601759997512640459354236693637725467391102767750823946784806045472773069219218499 : Int) * 1099511627776 ≤ (1702288530162 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2524853252208311677312969595793290903882617807989080393216840736680495980351484916051947723032576157730244569187385400605444339465921382606359899954889627974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G024082P02AtanPositive.hi) = N3.frac (1702288530162) 1099511627776 := root129_rup_cert (1702288530162 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P02AtanValue.lo = N3.frac (106393033135) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G024082P02AtanValue.hi = N3.frac (851144265081) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702288530160 : Int) * 68719476736 = (106393033135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P02AtanPositive.lo) = q11EdgeS000G024082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702288530162 : Int) * 549755813888 = (851144265081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P02AtanPositive.hi) = q11EdgeS000G024082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P02 : EV := ⟨⟨((-670535206733 : Rat) / 1099511627776), ((-335267603365 : Rat) / 549755813888)⟩, ⟨((709182645497 : Rat) / 1099511627776), ((354591322749 : Rat) / 549755813888)⟩, ⟨((106393033135 : Rat) / 68719476736), ((851144265081 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G024082P02AtU_exact : edge q11EdgeS000G024082P02U q11EdgeS000G024082Y = q11EdgeS000G024082P02 := by
  refine q11Edge082_exact q11EdgeS000G024082P02U q11EdgeS000G024082Y q11EdgeS000G024082P02LogArgument q11EdgeS000G024082P02AtanArgument q11EdgeS000G024082P02LogValue q11EdgeS000G024082P02AtanValue q11EdgeS000G024082P02
    q11EdgeS000G024082P02LogArgument_exact q11EdgeS000G024082P02AtanArgument_exact q11EdgeS000G024082P02LogValue_exact q11EdgeS000G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P02U = N3.frac (9530851763777536281221) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (9530851763777536281221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530851763777536281221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P02LogValue.lo = N3.frac (709182645497) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G024082P02LogValue.hi = N3.frac (354591322749) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (709182645497 : Int) * (1099511627776 : Int) = (709182645497 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) = N3.frac (709182645497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (354591322749 : Int) * (549755813888 : Int) = (354591322749 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) = N3.frac (354591322749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P02AtanValue.lo = N3.frac (106393033135) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G024082P02AtanValue.hi = N3.frac (851144265081) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((709182645497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390328982279 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390328982279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9530851763777536281221 : Int) * (-390328982279 : Int) * (5499499847705026835884036587520000 : Int) = (-3720167669207297853210991269482659 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3720167669207297853210991269482659) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (106393033135 : Int) * (537060532002444026941800448 : Int) = (35772215613349611754296875 : Int) * 1000353194777749529 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.lo) = N3.frac (35772215613349611754296875) (537060532002444026941800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3720167669207297853210991269482659 : Int) * 537060532002444026941800448 + (35772215613349611754296875 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-3353860181326597828846991269482659 : Int) * 5499499847705026835884036587520000 * 537060532002444026941800448 := rfl
  have hBridge57 : ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.lo)) = N3.frac (-3353860181326597828846991269482659) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((354591322749 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195164491139 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195164491139) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9530851763777536281221 : Int) * (-195164491139 : Int) * (2749749923852513417942018293760000 : Int) = (-1860083834598883500723606866600719 : Int) * 5001765973888747645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1860083834598883500723606866600719) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (851144265081 : Int) * (4296484256019552215534403584 : Int) = (286177724907133121083828125 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.hi) = N3.frac (286177724907133121083828125) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1860083834598883500723606866600719 : Int) * 4296484256019552215534403584 + (286177724907133121083828125 : Int) * 2749749923852513417942018293760000) * (2749749923852513417942018293760000 : Int) = (-1676930090658318303229956866600719 : Int) * 2749749923852513417942018293760000 * 4296484256019552215534403584 := rfl
  have hBridge77 : ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.hi)) = N3.frac (-1676930090658318303229956866600719) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-670535206733 : Int) * 5499499847705026835884036587520000 ≤ (-3353860181326597828846991269482659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5474087123152516078319977277423616 rfl
  have hInt80 : (-3353860181326597828846991269482659 : Int) * 1099511627776 < ((-670535206733 : Int)+1) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25412724552510757564059310096383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.lo))) = N3.frac (-670535206733) 1099511627776 := root129_rdn_cert (-670535206733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749749923852513417942018293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-670535206730 : Int)-1) * 2749749923852513417942018293760000 < (-1676930090658318303229956866600719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2713783634598408335320451756589055 rfl
  have hInt84 : (-1676930090658318303229956866600719 : Int) * 1099511627776 ≤ (-670535206730 : Int) * 2749749923852513417942018293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35966289254105082621566537170944 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.hi))) = N3.frac (-670535206730) 1099511627776 := root129_rup_cert (-670535206730 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P02.g.lo = N3.frac (-670535206733) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-670535206733 : Int) * 1099511627776 = (-670535206733 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.lo))) = q11EdgeS000G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P02.g.hi = N3.frac (-335267603365) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-670535206730 : Int) * 549755813888 = (-335267603365 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P02AtanValue.hi))) = q11EdgeS000G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P02.l.lo = N3.frac (709182645497) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (709182645497 : Int) * 1099511627776 = (709182645497 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.lo) = q11EdgeS000G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P02.l.hi = N3.frac (354591322749) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (354591322749 : Int) * 549755813888 = (354591322749 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P02LogValue.hi) = q11EdgeS000G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P02.a.lo = N3.frac (106393033135) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106393033135 : Int) * 68719476736 = (106393033135 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G024082P02AtanValue.lo = q11EdgeS000G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P02.a.hi = N3.frac (851144265081) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851144265081 : Int) * 549755813888 = (851144265081 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G024082P02AtanValue.hi = q11EdgeS000G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P02_exact : edge (q11EdgeS000G024082X - pinnedEdge 2) q11EdgeS000G024082Y = q11EdgeS000G024082P02 := by
  rw [q11EdgeS000G024082P02U_exact]
  exact q11EdgeS000G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
