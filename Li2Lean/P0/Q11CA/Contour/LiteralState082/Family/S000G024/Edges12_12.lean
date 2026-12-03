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
def q11EdgeS000G024082F03U : Rat := ((29537915659332526861221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082F03LogArgument : Rat := ((872534766216191612669028865632711490193610841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082F03AtanArgument : Rat := ((29537915659332526861221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082F03U_exact : q11EdgeS000G024082X + frequencyEdge 3 = q11EdgeS000G024082F03U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 2 + (7 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (29537915659332526861221 : Int) * 5001765973888747645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G024082X + frequencyEdge 3) = N3.frac (29537915659332526861221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082F03U = N3.frac (29537915659332526861221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29537915659332526861221 : Int) * 5001765973888747645000 = (29537915659332526861221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X + frequencyEdge 3) = q11EdgeS000G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082F03LogArgument_exact : q11EdgeS000G024082F03U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082F03LogArgument := by
  have hBridge1 : q11EdgeS000G024082F03U = N3.frac (29537915659332526861221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29537915659332526861221 : Int) * (29537915659332526861221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (872488461497841705043306365632711490193610841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082F03U * q11EdgeS000G024082F03U) = N3.frac (872488461497841705043306365632711490193610841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03U ^ 2) = (q11EdgeS000G024082F03U * q11EdgeS000G024082F03U) := pow_two q11EdgeS000G024082F03U
  have hBridge8 : (q11EdgeS000G024082F03U ^ 2) = N3.frac (872488461497841705043306365632711490193610841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872488461497841705043306365632711490193610841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082F03U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082F03LogArgument = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 = (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082F03U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082F03AtanArgument_exact : q11EdgeS000G024082F03U / q11EdgeS000G024082Y = q11EdgeS000G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G024082F03U = N3.frac (29537915659332526861221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29537915659332526861221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (29537915659332526861221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082F03U / q11EdgeS000G024082Y) = N3.frac (29537915659332526861221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082F03AtanArgument = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29537915659332526861221 : Int) * 215185311650000000000 = (29537915659332526861221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082F03U / q11EdgeS000G024082Y) = q11EdgeS000G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082F03LogK : Int := 5
def q11EdgeS000G024082F03LogDown : Rat := ((299588998929 : Rat) / 274877906944)
def q11EdgeS000G024082F03LogUp : Rat := ((1198355995717 : Rat) / 1099511627776)
def q11EdgeS000G024082F03LogY : Rat := ((24711091985 : Rat) / 574466905873)
theorem q11EdgeS000G024082F03LogK_exact : logRed q11EdgeS000G024082F03LogArgument = q11EdgeS000G024082F03LogK := by
  have hBridge1 : q11EdgeS000G024082F03LogArgument = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5243028669786164590504667870249204096150761 : Int) * 872534766216191612669028865632711490193610841 + (-182859798723198508493410335053354022007047828 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082F03LogArgument.num = (872534766216191612669028865632711490193610841 : Int) ∧ q11EdgeS000G024082F03LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (5243028669786164590504667870249204096150761) (-182859798723198508493410335053354022007047828) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872534766216191612669028865632711490193610841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872534766216191612669028865632711490193610841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872534766216191612669028865632711490193610841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800565211441640070031348465487777472800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872534766216191612669028865632711490193610841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082F03LogArgument / pow2z (5 : Int)) = N3.frac (872534766216191612669028865632711490193610841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800565211441640070031348465487777472800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800565211441640070031348465487777472799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872534766216191612669028865632711490193610841 : Int) * 3 ≤ (4 : Int) * 800565211441640070031348465487777472800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584656547117985442118307265052975420619167477 rfl
  have hBridge42 : (q11EdgeS000G024082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800565211441640070031348465487777472800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800565211441640070031348465487777472799999999 rfl
  have hInt45 : (2 : Int) * 800565211441640070031348465487777472800000000 ≤ (872534766216191612669028865632711490193610841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016473875765294697944389665922579524980832523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872534766216191612669028865632711490193610841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G024082F03LogDown_exact : rdn (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK) = q11EdgeS000G024082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogArgument = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800565211441640070031348465487777472800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872534766216191612669028865632711490193610841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK) = N3.frac (872534766216191612669028865632711490193610841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800565211441640070031348465487777472800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198355995716 : Int) * 800565211441640070031348465487777472800000000 ≤ (872534766216191612669028865632711490193610841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779790426741870299179159690277610658190319616 rfl
  have hInt18 : (872534766216191612669028865632711490193610841 : Int) * 1099511627776 < ((1198355995716 : Int)+1) * 800565211441640070031348465487777472800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20774784699769770852188775210166814609680383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK)) = N3.frac (1198355995716) 1099511627776 := root129_rdn_cert (1198355995716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F03LogDown = N3.frac (299588998929) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198355995716 : Int) * 274877906944 = (299588998929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK)) = q11EdgeS000G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F03LogUp_exact : rup (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK) = q11EdgeS000G024082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogArgument = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800565211441640070031348465487777472800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872534766216191612669028865632711490193610841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (872534766216191612669028865632711490193610841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK) = N3.frac (872534766216191612669028865632711490193610841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800565211441640070031348465487777472800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198355995717 : Int)-1) * 800565211441640070031348465487777472800000000 < (872534766216191612669028865632711490193610841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779790426741870299179159690277610658190319615 rfl
  have hInt18 : (872534766216191612669028865632711490193610841 : Int) * 1099511627776 ≤ (1198355995717 : Int) * 800565211441640070031348465487777472800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20774784699769770852188775210166814609680384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK)) = N3.frac (1198355995717) 1099511627776 := root129_rup_cert (1198355995717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F03LogUp = N3.frac (1198355995717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198355995717 : Int) * 1099511627776 = (1198355995717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082F03LogArgument / pow2z q11EdgeS000G024082F03LogK)) = q11EdgeS000G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F03LogY_exact : logCoordinate q11EdgeS000G024082F03LogDown = q11EdgeS000G024082F03LogY := by
  have hBridge1 : q11EdgeS000G024082F03LogDown = N3.frac (299588998929) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299588998929 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24711091985 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082F03LogDown - (1 : Rat)) = N3.frac (24711091985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299588998929 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574466905873 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082F03LogDown + (1 : Rat)) = N3.frac (574466905873) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24711091985 : Int) * 274877906944 * (574466905873 : Int) = (24711091985 : Int) * 274877906944 * (574466905873 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082F03LogDown - (1 : Rat)) / (q11EdgeS000G024082F03LogDown + (1 : Rat))) = N3.frac (24711091985) (574466905873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082F03LogDown = ((q11EdgeS000G024082F03LogDown - (1 : Rat)) / (q11EdgeS000G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082F03LogDown = N3.frac (24711091985) (574466905873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt23 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24711091985 : Int) * 574466905873 = (24711091985 : Int) * 574466905873 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082F03LogDown = q11EdgeS000G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082F03LogH0 : Rat := ((387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676 : Rat) / 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251)
def q11EdgeS000G024082F03LogH1 : Rat := ((391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193 : Rat) / 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219)
def q11EdgeS000G024082F03LogH2 : Rat := ((3562867961591606246941576322603570317775130921040169783557590635209810336 : Rat) / 17790792210009876281161863800687670973763540533209676820976285632509031055)
def q11EdgeS000G024082F03LogH3 : Rat := ((1542491319634072198853208083010879387510878336537 : Rat) / 10781898857933002388882466595372319953921143111459)
def q11EdgeS000G024082F03LogH4 : Rat := ((3635630227980100841975444 : Rat) / 32671210368386525947320771)
def q11EdgeS000G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F03LogP1 : Rat := ((610638067091131240225 : Rat) / 330012225943298241892129)
def q11EdgeS000G024082F03LogP2 : Rat := ((372878848980792897756918193094946658050625 : Rat) / 108908069272050529180630975710831514686072152641)
def q11EdgeS000G024082F03LogP3 : Rat := ((227694019600797207174903295285090550250752158270247437086390625 : Rat) / 35940994363656315719518916769066001967199071784261973375709667944462689)
def q11EdgeS000G024082F03LogP4 : Rat := ((139038636017240956646317588033383113318855360018000687516400822916232313125062890625 : Rat) / 11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881)
def q11EdgeS000G024082F03LogP5 : Rat := ((84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625 : Rat) / 3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649)
def q11EdgeS000G024082F03LogP6 : Rat := ((51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625 : Rat) / 1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721)
theorem q11EdgeS000G024082F03LogH6_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 6 0 = q11EdgeS000G024082F03LogH6 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082F03LogH5_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 5 1 = q11EdgeS000G024082F03LogH5 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330012225943298241892129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH6)) = q11EdgeS000G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 5 0 q11EdgeS000G024082F03LogH6 q11EdgeS000G024082F03LogH5 q11EdgeS000G024082F03LogH6_exact hBridge32
theorem q11EdgeS000G024082F03LogH4_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 4 2 = q11EdgeS000G024082F03LogH4 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH4 = N3.frac (3635630227980100841975444) (32671210368386525947320771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3630134485376280660813419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (1 : Int) * (3630134485376280660813419 : Int) = (610638067091131240225 : Int) * 330012225943298241892129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH5) = N3.frac (610638067091131240225) (3630134485376280660813419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3630134485376280660813419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32671210368386525947320771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3630134485376280660813419 + (610638067091131240225 : Int) * 9) * (32671210368386525947320771 : Int) = (3635630227980100841975444 : Int) * 9 * 3630134485376280660813419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH5)) = N3.frac (3635630227980100841975444) (32671210368386525947320771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32671210368386525947320771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32671210368386525947320771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3635630227980100841975444 : Int) * 32671210368386525947320771 = (3635630227980100841975444 : Int) * 32671210368386525947320771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH5)) = q11EdgeS000G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 4 1 q11EdgeS000G024082F03LogH5 q11EdgeS000G024082F03LogH4 q11EdgeS000G024082F03LogH5_exact hBridge32
theorem q11EdgeS000G024082F03LogH3_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 3 3 = q11EdgeS000G024082F03LogH3 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH3 = N3.frac (1542491319634072198853208083010879387510878336537) (10781898857933002388882466595372319953921143111459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH4 = N3.frac (3635630227980100841975444) (32671210368386525947320771) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32671210368386525947320771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (3635630227980100841975444 : Int) * (10781898857933002388882466595372319953921143111459 : Int) = (2220054215071857584284283671976536950715034900 : Int) * 330012225943298241892129 * 32671210368386525947320771 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH4) = N3.frac (2220054215071857584284283671976536950715034900) (10781898857933002388882466595372319953921143111459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10781898857933002388882466595372319953921143111459 + (2220054215071857584284283671976536950715034900 : Int) * 7) * (10781898857933002388882466595372319953921143111459 : Int) = (1542491319634072198853208083010879387510878336537 : Int) * 7 * 10781898857933002388882466595372319953921143111459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH4)) = N3.frac (1542491319634072198853208083010879387510878336537) (10781898857933002388882466595372319953921143111459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1542491319634072198853208083010879387510878336537 : Int) * 10781898857933002388882466595372319953921143111459 = (1542491319634072198853208083010879387510878336537 : Int) * 10781898857933002388882466595372319953921143111459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH4)) = q11EdgeS000G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 3 2 q11EdgeS000G024082F03LogH4 q11EdgeS000G024082F03LogH3 q11EdgeS000G024082F03LogH4_exact hBridge32
theorem q11EdgeS000G024082F03LogH2_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 2 4 = q11EdgeS000G024082F03LogH2 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH2 = N3.frac (3562867961591606246941576322603570317775130921040169783557590635209810336) (17790792210009876281161863800687670973763540533209676820976285632509031055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH3 = N3.frac (1542491319634072198853208083010879387510878336537) (10781898857933002388882466595372319953921143111459) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10781898857933002388882466595372319953921143111459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3558158442001975256232372760137534194752708106641935364195257126501806211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (1542491319634072198853208083010879387510878336537 : Int) * (3558158442001975256232372760137534194752708106641935364195257126501806211 : Int) = (941903917926198141840712493207224604484562879646883872466701741600825 : Int) * 330012225943298241892129 * 10781898857933002388882466595372319953921143111459 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH3) = N3.frac (941903917926198141840712493207224604484562879646883872466701741600825) (3558158442001975256232372760137534194752708106641935364195257126501806211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3558158442001975256232372760137534194752708106641935364195257126501806211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17790792210009876281161863800687670973763540533209676820976285632509031055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3558158442001975256232372760137534194752708106641935364195257126501806211 + (941903917926198141840712493207224604484562879646883872466701741600825 : Int) * 5) * (17790792210009876281161863800687670973763540533209676820976285632509031055 : Int) = (3562867961591606246941576322603570317775130921040169783557590635209810336 : Int) * 5 * 3558158442001975256232372760137534194752708106641935364195257126501806211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH3)) = N3.frac (3562867961591606246941576322603570317775130921040169783557590635209810336) (17790792210009876281161863800687670973763540533209676820976285632509031055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17790792210009876281161863800687670973763540533209676820976285632509031055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17790792210009876281161863800687670973763540533209676820976285632509031055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3562867961591606246941576322603570317775130921040169783557590635209810336 : Int) * 17790792210009876281161863800687670973763540533209676820976285632509031055 = (3562867961591606246941576322603570317775130921040169783557590635209810336 : Int) * 17790792210009876281161863800687670973763540533209676820976285632509031055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH3)) = q11EdgeS000G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 2 3 q11EdgeS000G024082F03LogH3 q11EdgeS000G024082F03LogH2 q11EdgeS000G024082F03LogH3_exact hBridge32
theorem q11EdgeS000G024082F03LogH1_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 1 5 = q11EdgeS000G024082F03LogH1 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH1 = N3.frac (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193) (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH2 = N3.frac (3562867961591606246941576322603570317775130921040169783557590635209810336) (17790792210009876281161863800687670973763540533209676820976285632509031055) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17790792210009876281161863800687670973763540533209676820976285632509031055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (3562867961591606246941576322603570317775130921040169783557590635209810336 : Int) * (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) = (435124561073443451631057913960251209908027950073548789895910549616398754062235216201340793120 : Int) * 330012225943298241892129 * 17790792210009876281161863800687670973763540533209676820976285632509031055 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH2) = N3.frac (435124561073443451631057913960251209908027950073548789895910549616398754062235216201340793120) (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 + (435124561073443451631057913960251209908027950073548789895910549616398754062235216201340793120 : Int) * 3) * (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) = (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193 : Int) * 3 * 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH2)) = N3.frac (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193) (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193 : Int) * 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 = (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193 : Int) * 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH2)) = q11EdgeS000G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 1 4 q11EdgeS000G024082F03LogH2 q11EdgeS000G024082F03LogH1 q11EdgeS000G024082F03LogH2_exact hBridge32
theorem q11EdgeS000G024082F03LogH0_exact : hsum (q11EdgeS000G024082F03LogY ^ 2) 0 6 = q11EdgeS000G024082F03LogH0 := by
  have hBridge1 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt2 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge6 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge8 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F03LogH0 = N3.frac (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676) (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F03LogH1 = N3.frac (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193) (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219) := rfl
  have hInt19 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (610638067091131240225 : Int) * (391847053795743413924394578592853804838343337671660748275422215588086770989711669272236248864193 : Int) * (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) = (239276727525187279097691580754025439729514225755179534003061813161357330457488885786949614909695671553126655683763425 : Int) * 330012225943298241892129 * 1174235787704009911418290562036680660885305929164761598456578915115411116706948302168104724213219 := rfl
  have hBridge23 : ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH1) = N3.frac (239276727525187279097691580754025439729514225755179534003061813161357330457488885786949614909695671553126655683763425) (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 + (239276727525187279097691580754025439729514225755179534003061813161357330457488885786949614909695671553126655683763425 : Int) * 1) * (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) = (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676 : Int) * 1 * 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH1)) = N3.frac (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676) (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676 : Int) * 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 = (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676 : Int) * 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F03LogY ^ 2) * q11EdgeS000G024082F03LogH1)) = q11EdgeS000G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 0 5 q11EdgeS000G024082F03LogH1 q11EdgeS000G024082F03LogH0 q11EdgeS000G024082F03LogH1_exact hBridge32
theorem q11EdgeS000G024082F03LogP0_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F03LogP0 := by
  have hBridge1 : q11EdgeS000G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082F03LogP1_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F03LogP1 := by
  have hBridge1 : q11EdgeS000G024082F03LogP1 = N3.frac (610638067091131240225) (330012225943298241892129) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (610638067091131240225 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 1 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP0 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (610638067091131240225 : Int) * 330012225943298241892129 = (610638067091131240225 : Int) * 330012225943298241892129 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP0 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 0 q11EdgeS000G024082F03LogP0 q11EdgeS000G024082F03LogP1 q11EdgeS000G024082F03LogP0_exact hBridge19
theorem q11EdgeS000G024082F03LogP2_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F03LogP2 := by
  have hBridge1 : q11EdgeS000G024082F03LogP2 = N3.frac (372878848980792897756918193094946658050625) (108908069272050529180630975710831514686072152641) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP1 = N3.frac (610638067091131240225) (330012225943298241892129) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108908069272050529180630975710831514686072152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610638067091131240225 : Int) * (610638067091131240225 : Int) * (108908069272050529180630975710831514686072152641 : Int) = (372878848980792897756918193094946658050625 : Int) * 330012225943298241892129 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP1 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (372878848980792897756918193094946658050625) (108908069272050529180630975710831514686072152641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108908069272050529180630975710831514686072152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108908069272050529180630975710831514686072152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372878848980792897756918193094946658050625 : Int) * 108908069272050529180630975710831514686072152641 = (372878848980792897756918193094946658050625 : Int) * 108908069272050529180630975710831514686072152641 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP1 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 1 q11EdgeS000G024082F03LogP1 q11EdgeS000G024082F03LogP2 q11EdgeS000G024082F03LogP1_exact hBridge19
theorem q11EdgeS000G024082F03LogP3_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F03LogP3 := by
  have hBridge1 : q11EdgeS000G024082F03LogP3 = N3.frac (227694019600797207174903295285090550250752158270247437086390625) (35940994363656315719518916769066001967199071784261973375709667944462689) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP2 = N3.frac (372878848980792897756918193094946658050625) (108908069272050529180630975710831514686072152641) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (108908069272050529180630975710831514686072152641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35940994363656315719518916769066001967199071784261973375709667944462689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372878848980792897756918193094946658050625 : Int) * (610638067091131240225 : Int) * (35940994363656315719518916769066001967199071784261973375709667944462689 : Int) = (227694019600797207174903295285090550250752158270247437086390625 : Int) * 108908069272050529180630975710831514686072152641 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP2 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (227694019600797207174903295285090550250752158270247437086390625) (35940994363656315719518916769066001967199071784261973375709667944462689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35940994363656315719518916769066001967199071784261973375709667944462689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35940994363656315719518916769066001967199071784261973375709667944462689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227694019600797207174903295285090550250752158270247437086390625 : Int) * 35940994363656315719518916769066001967199071784261973375709667944462689 = (227694019600797207174903295285090550250752158270247437086390625 : Int) * 35940994363656315719518916769066001967199071784261973375709667944462689 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP2 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 2 q11EdgeS000G024082F03LogP2 q11EdgeS000G024082F03LogP3 q11EdgeS000G024082F03LogP2_exact hBridge19
theorem q11EdgeS000G024082F03LogP4_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F03LogP4 := by
  have hBridge1 : q11EdgeS000G024082F03LogP4 = N3.frac (139038636017240956646317588033383113318855360018000687516400822916232313125062890625) (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP3 = N3.frac (227694019600797207174903295285090550250752158270247437086390625) (35940994363656315719518916769066001967199071784261973375709667944462689) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (35940994363656315719518916769066001967199071784261973375709667944462689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227694019600797207174903295285090550250752158270247437086390625 : Int) * (610638067091131240225 : Int) * (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 : Int) = (139038636017240956646317588033383113318855360018000687516400822916232313125062890625 : Int) * 35940994363656315719518916769066001967199071784261973375709667944462689 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP3 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (139038636017240956646317588033383113318855360018000687516400822916232313125062890625) (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139038636017240956646317588033383113318855360018000687516400822916232313125062890625 : Int) * 11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 = (139038636017240956646317588033383113318855360018000687516400822916232313125062890625 : Int) * 11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP3 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 3 q11EdgeS000G024082F03LogP3 q11EdgeS000G024082F03LogP4 q11EdgeS000G024082F03LogP3_exact hBridge19
theorem q11EdgeS000G024082F03LogP5_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F03LogP5 := by
  have hBridge1 : q11EdgeS000G024082F03LogP5 = N3.frac (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625) (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP4 = N3.frac (139038636017240956646317588033383113318855360018000687516400822916232313125062890625) (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139038636017240956646317588033383113318855360018000687516400822916232313125062890625 : Int) * (610638067091131240225 : Int) * (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 : Int) = (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625 : Int) * 11860967552565756680992833959966471322073797264290521196531100152680920370777255577455603274881 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP4 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625) (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625 : Int) * 3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 = (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625 : Int) * 3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP4 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 4 q11EdgeS000G024082F03LogP4 q11EdgeS000G024082F03LogP5 q11EdgeS000G024082F03LogP4_exact hBridge19
theorem q11EdgeS000G024082F03LogP6_exact : (q11EdgeS000G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F03LogP6 := by
  have hBridge1 : q11EdgeS000G024082F03LogP6 = N3.frac (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625) (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721) := rfl
  have hBridge2 : q11EdgeS000G024082F03LogP5 = N3.frac (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625) (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649) := rfl
  have hBridge3 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hInt4 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge8 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge10 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge9.trans hBridge8
  have hInt11 : (3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84902283948555359779181697486651774264180613513300029865515310281049684630193984763989948628779775390625 : Int) * (610638067091131240225 : Int) * (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 : Int) = (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625 : Int) * 3914264303863459660577926779901570476495158234347513472163126080339310706966864560636113273943217486073976678337311649 * 330012225943298241892129 := rfl
  have hBridge15 : (q11EdgeS000G024082F03LogP5 * (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625) (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625 : Int) * 1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 = (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625 : Int) * 1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 := rfl
  have hBridge19 : (q11EdgeS000G024082F03LogP5 * (q11EdgeS000G024082F03LogY ^ 2)) = q11EdgeS000G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03LogY ^ 2) 5 q11EdgeS000G024082F03LogP5 q11EdgeS000G024082F03LogP6 q11EdgeS000G024082F03LogP5_exact hBridge19
def q11EdgeS000G024082F03LogPositive : QI := ⟨((61019810013 : Rat) / 17179869184), ((1952633920417 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082F03LogPositive_exact : logPos q11EdgeS000G024082F03LogArgument q11EdgeS000G024082F03LogK = q11EdgeS000G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082F03LogArgument q11EdgeS000G024082F03LogK q11EdgeS000G024082F03LogDown q11EdgeS000G024082F03LogUp q11EdgeS000G024082F03LogY q11EdgeS000G024082F03LogH0 q11EdgeS000G024082F03LogP6 q11EdgeS000G024082F03LogPositive
    q11EdgeS000G024082F03LogDown_exact q11EdgeS000G024082F03LogUp_exact q11EdgeS000G024082F03LogY_exact q11EdgeS000G024082F03LogH0_exact q11EdgeS000G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03LogDown = N3.frac (299588998929) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G024082F03LogUp = N3.frac (1198355995717) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082F03LogY = N3.frac (24711091985) (574466905873) := rfl
  have hBridge7 : q11EdgeS000G024082F03LogH0 = N3.frac (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676) (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251) := rfl
  have hBridge8 : q11EdgeS000G024082F03LogP6 = N3.frac (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625) (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299588998929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299588998928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574466905873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574466905872 rfl
  have hInt15 : (0 : Int) * 574466905873 ≤ (24711091985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24711091985 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24711091985 : Int) * (387751442810007693676312442791009502612750179426159013278152543766753117320177080388762163735288226792876817811077616676 : Int) * (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) = (9581761570594566996993059589408685950072767517625069892353263899881974666884392529975441388350338562766320587703625337655205941860 : Int) * 574466905873 * 387512166082482506397214751210255477173020665200403833744149481953591759989719591502975214120378531121323691155393853251 := rfl
  have hBridge21 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0) = N3.frac (9581761570594566996993059589408685950072767517625069892353263899881974666884392529975441388350338562766320587703625337655205941860) (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9581761570594566996993059589408685950072767517625069892353263899881974666884392529975441388350338562766320587703625337655205941860 : Int) * (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) = (19163523141189133993986119178817371900145535035250139784706527799763949333768785059950882776700677125532641175407250675310411883720 : Int) * 1 * 222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) = N3.frac (19163523141189133993986119178817371900145535035250139784706527799763949333768785059950882776700677125532641175407250675310411883720) (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (742070541568358448295065542702058123677875646707508034140874259754078695221541564741925932014614016031718027372092720704851712394611960201326820334164433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24711091985 : Int) * (51844566561968222772216018628775707966378938746027125130988965283099356338179015766504971751984540551200158981619590087890625 : Int) * (742070541568358448295065542702058123677875646707508034140874259754078695221541564741925932014614016031718027372092720704851712394611960201326820334164433 : Int) = (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 574466905873 * 1291755075848375054920586103661422332382148194486317119267853062193796824425171954890509863914961132241302845679918386989208648238896913110721 := rfl
  have hBridge31 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) = N3.frac (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625) (742070541568358448295065542702058123677875646707508034140874259754078695221541564741925932014614016031718027372092720704851712394611960201326820334164433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574466905873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24711091985 : Int) * (24711091985 : Int) * (330012225943298241892129 : Int) = (610638067091131240225 : Int) * 574466905873 * 574466905873 := rfl
  have hBridge36 : (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) = N3.frac (610638067091131240225) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082F03LogY ^ 2) = (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogY) := pow_two q11EdgeS000G024082F03LogY
  have hBridge38 : (q11EdgeS000G024082F03LogY ^ 2) = N3.frac (610638067091131240225) (330012225943298241892129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 330012225943298241892129 - (610638067091131240225 : Int) * 1) * (330012225943298241892129 : Int) = (329401587876207110651904 : Int) * 1 * 330012225943298241892129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2)) = N3.frac (329401587876207110651904) (330012225943298241892129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (742070541568358448295065542702058123677875646707508034140874259754078695221541564741925932014614016031718027372092720704851712394611960201326820334164433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (330012225943298241892129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (740697451465852888446897486524475491632262166965614818773490762145484887448600987831213623896791841664172226441586688134509449369216971726107905630404608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329401587876207110651904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 330012225943298241892129 * (740697451465852888446897486524475491632262166965614818773490762145484887448600987831213623896791841664172226441586688134509449369216971726107905630404608 : Int) = (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 742070541568358448295065542702058123677875646707508034140874259754078695221541564741925932014614016031718027372092720704851712394611960201326820334164433 * (329401587876207110651904 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))) = N3.frac (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625) (740697451465852888446897486524475491632262166965614818773490762145484887448600987831213623896791841664172226441586688134509449369216971726107905630404608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (740697451465852888446897486524475491632262166965614818773490762145484887448600987831213623896791841664172226441586688134509449369216971726107905630404608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * (370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 : Int) = (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 1 * 740697451465852888446897486524475491632262166965614818773490762145484887448600987831213623896791841664172226441586688134509449369216971726107905630404608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2)))) = N3.frac (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625) (370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G024082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G024082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G024082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198355995717 : Int) * 274877906944 - (299588998929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198355995716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299588998929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1198355995716 : Int) = (1 : Int) * 1099511627776 * (299588998929 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) / q11EdgeS000G024082F03LogDown) = N3.frac (1) (1198355995716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19163523141189133993986119178817371900145535035250139784706527799763949333768785059950882776700677125532641175407250675310411883720 : Int) * 370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 - (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123) * (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) = (95643862909244557463060721560617999348210154714655568298952159203991581593112598191641341940837865393950873357150762175019481899859521201959714197041805 : Int) * 222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 * 370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) = N3.frac (95643862909244557463060721560617999348210154714655568298952159203991581593112598191641341940837865393950873357150762175019481899859521201959714197041805) (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((95643862909244557463060721560617999348210154714655568298952159203991581593112598191641341940837865393950873357150762175019481899859521201959714197041805 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) * (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Int) = (376342438592475986882920268468483771502545706596745999693971090885750157065468932741553677169328467287470752211246637416355130718359686181241904567153369490780008794877 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogK : Rat) * L2.lo)) = N3.frac (376342438592475986882920268468483771502545706596745999693971090885750157065468932741553677169328467287470752211246637416355130718359686181241904567153369490780008794877) (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19163523141189133993986119178817371900145535035250139784706527799763949333768785059950882776700677125532641175407250675310411883720 : Int) * 370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 + (1281135853235251955571201738626150087490687242719756842416973495130639760367034426002869638923116587858669730741425614939859468994140625 : Int) * 222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123) * (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) = (95643862909244565149875840972129732775420586471556093243075615522532636094953568975479904143044421411168706895850289327037866348413210841116528161885555 : Int) * 222612915037547821156657886832868946037436362610764235841088661613875709740282652019603672929543514128803458030130563311784992043123 * 370348725732926444223448743262237745816131083482807409386745381072742443724300493915606811948395920832086113220793344067254724684608485863053952815202304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) = N3.frac (95643862909244565149875840972129732775420586471556093243075615522532636094953568975479904143044421411168706895850289327037866348413210841116528161885555) (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198355995716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((95643862909244565149875840972129732775420586471556093243075615522532636094953568975479904143044421411168706895850289327037866348413210841116528161885555 : Int) * 1198355995716 + (1 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) * (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) = (95643862910171707152061047763794123094555268790183756728258092681809151832813454311861288525318696442551853470775986087135921477658470469925093986569587 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 * 1198355995716 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) / q11EdgeS000G024082F03LogDown)) = N3.frac (95643862910171707152061047763794123094555268790183756728258092681809151832813454311861288525318696442551853470775986087135921477658470469925093986569587) (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((95643862910171707152061047763794123094555268790183756728258092681809151832813454311861288525318696442551853470775986087135921477658470469925093986569587 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912) * (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Int) = (376342438592564406768036421907926408031485606539569577061424465722677540619975428869284150043049145469818534564919729564620752979036151161269503964793303008993834906883 : Int) * 1111046177198779332670346229786713237448393250448422228160236143218227331172901481746820435845187762496258339662380032201764174053825457589161858445606912 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) / q11EdgeS000G024082F03LogDown)) + ((q11EdgeS000G024082F03LogK : Rat) * L2.hi)) = N3.frac (376342438592564406768036421907926408031485606539569577061424465722677540619975428869284150043049145469818534564919729564620752979036151161269503964793303008993834906883) (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905267840832 : Int) * 105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 ≤ (376342438592475986882920268468483771502545706596745999693971090885750157065468932741553677169328467287470752211246637416355130718359686181241904567153369490780008794877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71397042174883903485283413229885577223538158736480823892277000410685672155260388867300682862851198483213397374864495628295605339684043062397545652303693974806359703552 rfl
  have hInt114 : (376342438592475986882920268468483771502545706596745999693971090885750157065468932741553677169328467287470752211246637416355130718359686181241904567153369490780008794877 : Int) * 1099511627776 < ((3905267840832 : Int)+1) * 105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34560578178698415075349886577349495622721268376901728079181066836536020041862326295626986266061513852016317940227594234696125736921320553512207998896306025193640296447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogK : Rat) * L2.lo))) = N3.frac (3905267840832) 1099511627776 := root129_rdn_cert (3905267840832 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905267840834 : Int)-1) * 105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 < (376342438592564406768036421907926408031485606539569577061424465722677540619975428869284150043049145469818534564919729564620752979036151161269503964793303008993834906883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62658113633130367958004445534478422185799612503231322655524979487594357725310715687208375557797611178853762570551472823224879346683822551208187352810186415536716382207 rfl
  have hInt118 : (376342438592564406768036421907926408031485606539569577061424465722677540619975428869284150043049145469818534564919729564620752979036151161269503964793303008993834906883 : Int) * 1099511627776 ≤ (3905267840834 : Int) * 105957620353582318560633299807235072846259427113382551971458067247221692197122715162927669128912712335229715315092089862991731076605363615909753651200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43299506720451950602628854272756650660459814610151229315933087759627334471811999475719293571115101156375952744540617039766851729921541064701566298389813584463283617792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) / q11EdgeS000G024082F03LogDown)) + ((q11EdgeS000G024082F03LogK : Rat) * L2.hi))) = N3.frac (3905267840834) 1099511627776 := root129_rup_cert (3905267840834 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082F03LogPositive.lo = N3.frac (61019810013) (17179869184) := rfl
  have hBridge121 : q11EdgeS000G024082F03LogPositive.hi = N3.frac (1952633920417) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905267840832 : Int) * 17179869184 = (61019810013 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogK : Rat) * L2.lo))) = q11EdgeS000G024082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905267840834 : Int) * 549755813888 = (1952633920417 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F03LogY * q11EdgeS000G024082F03LogP6) / ((1 : Rat) - (q11EdgeS000G024082F03LogY ^ 2))))) + ((q11EdgeS000G024082F03LogUp - q11EdgeS000G024082F03LogDown) / q11EdgeS000G024082F03LogDown)) + ((q11EdgeS000G024082F03LogK : Rat) * L2.hi))) = q11EdgeS000G024082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082F03LogValue : QI := ⟨((61019810013 : Rat) / 17179869184), ((1952633920417 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082F03LogValue_exact : logI q11EdgeS000G024082F03LogArgument = q11EdgeS000G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082F03LogArgument q11EdgeS000G024082F03LogK q11EdgeS000G024082F03LogPositive q11EdgeS000G024082F03LogValue q11EdgeS000G024082F03LogK_exact q11EdgeS000G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03LogArgument = N3.frac (872534766216191612669028865632711490193610841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (872534766216191612669028865632711490193610841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872534766216191612669028865632711490193610840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F03LogPositive.lo = N3.frac (61019810013) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G024082F03LogPositive.hi = N3.frac (1952633920417) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082F03LogValue.lo = N3.frac (61019810013) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G024082F03LogValue.hi = N3.frac (1952633920417) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61019810013 : Int) * 17179869184 = (61019810013 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G024082F03LogPositive.lo = q11EdgeS000G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952633920417 : Int) * 549755813888 = (1952633920417 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082F03LogPositive.hi = q11EdgeS000G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082F03AtanMagnitude : Rat := ((29537915659332526861221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082F03AtanReduced : Rat := ((215185311650000000000 : Rat) / 29537915659332526861221)
def q11EdgeS000G024082F03AtanRatio : Rat := ((215185311650000000000 : Rat) / 29537915659332526861221)
def q11EdgeS000G024082F03AtanDown : Rat := ((2002500405 : Rat) / 274877906944)
def q11EdgeS000G024082F03AtanUp : Rat := ((8010001621 : Rat) / 1099511627776)
def q11EdgeS000G024082F03AtanIndex : Nat := 0
theorem q11EdgeS000G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082F03AtanArgument = q11EdgeS000G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082F03AtanArgument = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (29537915659332526861221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29537915659332526861221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082F03AtanMagnitude = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29537915659332526861221 : Int) * 215185311650000000000 = (29537915659332526861221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082F03AtanArgument = q11EdgeS000G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082F03AtanMagnitude = q11EdgeS000G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G024082F03AtanMagnitude = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (29537915659332526861221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29322730347682526861220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (29537915659332526861221 : Int) = (215185311650000000000 : Int) * 1 * (29537915659332526861221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082F03AtanMagnitude) = N3.frac (215185311650000000000) (29537915659332526861221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082F03AtanReduced = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hInt14 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 29537915659332526861221 = (215185311650000000000 : Int) * 29537915659332526861221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082F03AtanMagnitude) = q11EdgeS000G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082F03AtanIndex_exact : atIdx q11EdgeS000G024082F03AtanReduced = q11EdgeS000G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G024082F03AtanReduced = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29537915659332526861221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29537915659332526861220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 29537915659332526861221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27816433166132526861220 rfl
  have hBridge13 : q11EdgeS000G024082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082F03AtanIndex]
theorem q11EdgeS000G024082F03AtanRatio_exact : (q11EdgeS000G024082F03AtanReduced - (q11EdgeS000G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082F03AtanReduced * ((q11EdgeS000G024082F03AtanIndex : Rat) / 4)) = q11EdgeS000G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G024082F03AtanReduced = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 29537915659332526861221) * (29537915659332526861221 : Int) = (215185311650000000000 : Int) * 29537915659332526861221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082F03AtanReduced - ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (29537915659332526861221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29537915659332526861221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082F03AtanReduced * ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082F03AtanReduced * ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (29537915659332526861221 : Int) = (215185311650000000000 : Int) * 29537915659332526861221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F03AtanReduced - ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F03AtanReduced * ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (29537915659332526861221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082F03AtanRatio = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hInt35 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29537915659332526861221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 29537915659332526861221 = (215185311650000000000 : Int) * 29537915659332526861221 := rfl
  have hBridge38 : ((q11EdgeS000G024082F03AtanReduced - ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F03AtanReduced * ((q11EdgeS000G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082F03AtanDown_exact : rdn q11EdgeS000G024082F03AtanRatio = q11EdgeS000G024082F03AtanDown := by
  have hBridge1 : q11EdgeS000G024082F03AtanRatio = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hInt2 : 0 < (29537915659332526861221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8010001620 : Int) * 29537915659332526861221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3100448113326274821980 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((8010001620 : Int)+1) * 29537915659332526861221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26437467546006252039240 rfl
  have hBridge5 : (rdn q11EdgeS000G024082F03AtanRatio) = N3.frac (8010001620) 1099511627776 := root129_rdn_cert (8010001620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8010001620 : Int) * 274877906944 = (2002500405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082F03AtanRatio) = q11EdgeS000G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082F03AtanUp_exact : rup q11EdgeS000G024082F03AtanRatio = q11EdgeS000G024082F03AtanUp := by
  have hBridge1 : q11EdgeS000G024082F03AtanRatio = N3.frac (215185311650000000000) (29537915659332526861221) := rfl
  have hInt2 : 0 < (29537915659332526861221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8010001621 : Int)-1) * 29537915659332526861221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3100448113326274821979 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (8010001621 : Int) * 29537915659332526861221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26437467546006252039241 rfl
  have hBridge5 : (rup q11EdgeS000G024082F03AtanRatio) = N3.frac (8010001621) 1099511627776 := root129_rup_cert (8010001621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F03AtanUp = N3.frac (8010001621) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8010001621 : Int) * 1099511627776 = (8010001621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082F03AtanRatio) = q11EdgeS000G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082F03AtanH0 : Rat := ((189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G024082F03AtanH1 : Rat := ((2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G024082F03AtanH2 : Rat := ((33213395225515316770344405633543507251509740424534357335810381321035237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G024082F03AtanH3 : Rat := ((62796306364136516400368787738239106394561228631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G024082F03AtanH4 : Rat := ((831100410914209331134271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F03AtanP1 : Rat := ((4010007872025164025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G024082F03AtanP2 : Rat := ((16080163133703784260683042828154200625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G024082F03AtanP3 : Rat := ((64481580749601005028629302207541922342921063008382515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G024082F03AtanP4 : Rat := ((258571646406526307133937565652675639841609286260607213845982512832750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G024082F03AtanP5 : Rat := ((1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G024082F03AtanP6 : Rat := ((4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G024082F03AtanH6_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 6 0 = q11EdgeS000G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082F03AtanH5_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 5 1 = q11EdgeS000G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4010007872025164025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH6)) = q11EdgeS000G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 5 0 q11EdgeS000G024082F03AtanH6 q11EdgeS000G024082F03AtanH5 q11EdgeS000G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9870dbe665bb7257 : q11EdgeS000G024082F03AtanH4 = N3.frac (831100410914209331134271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanH4_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 4 2 = q11EdgeS000G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH4 = N3.frac (831100410914209331134271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9870dbe665bb7257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4010007872025164025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-4010007872025164025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH5) = N3.frac (-4010007872025164025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-4010007872025164025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831100410914209331134271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH5)) = N3.frac (831100410914209331134271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831100410914209331134271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831100410914209331134271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH5)) = q11EdgeS000G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 4 1 q11EdgeS000G024082F03AtanH5 q11EdgeS000G024082F03AtanH4 q11EdgeS000G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a91153c6d7498750 : q11EdgeS000G024082F03AtanH3 = N3.frac (62796306364136516400368787738239106394561228631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanH3_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 3 3 = q11EdgeS000G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH3 = N3.frac (62796306364136516400368787738239106394561228631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a91153c6d7498750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH4 = N3.frac (831100410914209331134271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9870dbe665bb7257
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4010007872025164025 : Int) * (831100410914209331134271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-370302132245480885113559648382800897088975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH4) = N3.frac (-370302132245480885113559648382800897088975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-370302132245480885113559648382800897088975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62796306364136516400368787738239106394561228631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH4)) = N3.frac (62796306364136516400368787738239106394561228631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62796306364136516400368787738239106394561228631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62796306364136516400368787738239106394561228631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH4)) = q11EdgeS000G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 3 2 q11EdgeS000G024082F03AtanH4 q11EdgeS000G024082F03AtanH3 q11EdgeS000G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf71830563962b38 : q11EdgeS000G024082F03AtanH2 = N3.frac (33213395225515316770344405633543507251509740424534357335810381321035237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanH2_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 2 4 = q11EdgeS000G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH2 = N3.frac (33213395225515316770344405633543507251509740424534357335810381321035237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bf71830563962b38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH3 = N3.frac (62796306364136516400368787738239106394561228631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a91153c6d7498750
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4010007872025164025 : Int) * (62796306364136516400368787738239106394561228631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-251813682854291337071390732935547682244300807125592181853301199775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH3) = N3.frac (-251813682854291337071390732935547682244300807125592181853301199775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-251813682854291337071390732935547682244300807125592181853301199775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33213395225515316770344405633543507251509740424534357335810381321035237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH3)) = N3.frac (33213395225515316770344405633543507251509740424534357335810381321035237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33213395225515316770344405633543507251509740424534357335810381321035237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33213395225515316770344405633543507251509740424534357335810381321035237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH3)) = q11EdgeS000G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 2 3 q11EdgeS000G024082F03AtanH3 q11EdgeS000G024082F03AtanH2 q11EdgeS000G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0916c7a6869cf4b6 : q11EdgeS000G024082F03AtanH1 = N3.frac (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanH1_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 1 5 = q11EdgeS000G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH1 = N3.frac (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0916c7a6869cf4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH2 = N3.frac (33213395225515316770344405633543507251509740424534357335810381321035237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bf71830563962b38
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4010007872025164025 : Int) * (33213395225515316770344405633543507251509740424534357335810381321035237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-26637195262199883642688886162152495443003154528424813449369413955606065078041545545949785 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH2) = N3.frac (-26637195262199883642688886162152495443003154528424813449369413955606065078041545545949785) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-26637195262199883642688886162152495443003154528424813449369413955606065078041545545949785 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH2)) = N3.frac (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH2)) = q11EdgeS000G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 1 4 q11EdgeS000G024082F03AtanH2 q11EdgeS000G024082F03AtanH1 q11EdgeS000G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ccdb70f8eaa771bd : q11EdgeS000G024082F03AtanH0 = N3.frac (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanH0_exact : hsum (-q11EdgeS000G024082F03AtanDown ^ 2) 0 6 = q11EdgeS000G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge8 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (-4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F03AtanH0 = N3.frac (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ccdb70f8eaa771bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F03AtanH1 = N3.frac (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0916c7a6869cf4b6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4010007872025164025 : Int) * (2509548411258300258631797021461867436929080051532848186343376925362730943113196697381307717877 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-3354436294791342600470918718244652791983022160364818729153879415283352310945384613034739931287981929896449924975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH1) = N3.frac (-3354436294791342600470918718244652791983022160364818729153879415283352310945384613034739931287981929896449924975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-3354436294791342600470918718244652791983022160364818729153879415283352310945384613034739931287981929896449924975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH1)) = N3.frac (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F03AtanDown ^ 2)) * q11EdgeS000G024082F03AtanH1)) = q11EdgeS000G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F03AtanDown ^ 2) 0 5 q11EdgeS000G024082F03AtanH1 q11EdgeS000G024082F03AtanH0 q11EdgeS000G024082F03AtanH1_exact hBridge33
theorem q11EdgeS000G024082F03AtanP0_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80c97f1fcf35f5c4 : q11EdgeS000G024082F03AtanP1 = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP1_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP1 = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80c97f1fcf35f5c4
  have hBridge2 : q11EdgeS000G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP0 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4010007872025164025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (4010007872025164025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP0 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 0 q11EdgeS000G024082F03AtanP0 q11EdgeS000G024082F03AtanP1 q11EdgeS000G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7ee03768ebcbd5b : q11EdgeS000G024082F03AtanP2 = N3.frac (16080163133703784260683042828154200625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP2_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP2 = N3.frac (16080163133703784260683042828154200625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f7ee03768ebcbd5b
  have hBridge2 : q11EdgeS000G024082F03AtanP1 = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80c97f1fcf35f5c4
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4010007872025164025 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (16080163133703784260683042828154200625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP1 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (16080163133703784260683042828154200625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16080163133703784260683042828154200625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (16080163133703784260683042828154200625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP1 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 1 q11EdgeS000G024082F03AtanP1 q11EdgeS000G024082F03AtanP2 q11EdgeS000G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_453f96a3a2190a74 : q11EdgeS000G024082F03AtanP3 = N3.frac (64481580749601005028629302207541922342921063008382515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP3_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP3 = N3.frac (64481580749601005028629302207541922342921063008382515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_453f96a3a2190a74
  have hBridge2 : q11EdgeS000G024082F03AtanP2 = N3.frac (16080163133703784260683042828154200625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f7ee03768ebcbd5b
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16080163133703784260683042828154200625 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (64481580749601005028629302207541922342921063008382515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP2 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (64481580749601005028629302207541922342921063008382515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64481580749601005028629302207541922342921063008382515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (64481580749601005028629302207541922342921063008382515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP2 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 2 q11EdgeS000G024082F03AtanP2 q11EdgeS000G024082F03AtanP3 q11EdgeS000G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c454134ee52a4897 : q11EdgeS000G024082F03AtanP4 = N3.frac (258571646406526307133937565652675639841609286260607213845982512832750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP4_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP4 = N3.frac (258571646406526307133937565652675639841609286260607213845982512832750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c454134ee52a4897
  have hBridge2 : q11EdgeS000G024082F03AtanP3 = N3.frac (64481580749601005028629302207541922342921063008382515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_453f96a3a2190a74
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64481580749601005028629302207541922342921063008382515625 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (258571646406526307133937565652675639841609286260607213845982512832750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP3 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (258571646406526307133937565652675639841609286260607213845982512832750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258571646406526307133937565652675639841609286260607213845982512832750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (258571646406526307133937565652675639841609286260607213845982512832750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP3 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 3 q11EdgeS000G024082F03AtanP3 q11EdgeS000G024082F03AtanP4 q11EdgeS000G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e93f2f43ce4341bb : q11EdgeS000G024082F03AtanP5 = N3.frac (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP5_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP5 = N3.frac (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e93f2f43ce4341bb
  have hBridge2 : q11EdgeS000G024082F03AtanP4 = N3.frac (258571646406526307133937565652675639841609286260607213845982512832750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c454134ee52a4897
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258571646406526307133937565652675639841609286260607213845982512832750390625 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP4 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP4 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 4 q11EdgeS000G024082F03AtanP4 q11EdgeS000G024082F03AtanP5 q11EdgeS000G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80df60f48475bedb : q11EdgeS000G024082F03AtanP6 = N3.frac (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanP6_exact : (q11EdgeS000G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G024082F03AtanP6 = N3.frac (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_80df60f48475bedb
  have hBridge2 : q11EdgeS000G024082F03AtanP5 = N3.frac (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e93f2f43ce4341bb
  have hBridge3 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2002500405 : Int) * (2002500405 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4010007872025164025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F03AtanDown ^ 2) = (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanDown) := pow_two q11EdgeS000G024082F03AtanDown
  have hBridge10 : (q11EdgeS000G024082F03AtanDown ^ 2) = N3.frac (4010007872025164025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1036874337572677707156644384779622216878013142171201623142071348478070735919811151648447265625 : Int) * (4010007872025164025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F03AtanP5 * (q11EdgeS000G024082F03AtanDown ^ 2)) = N3.frac (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F03AtanP5 * (q11EdgeS000G024082F03AtanDown ^ 2)) = q11EdgeS000G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F03AtanDown ^ 2) 5 q11EdgeS000G024082F03AtanP5 q11EdgeS000G024082F03AtanP6 q11EdgeS000G024082F03AtanP5_exact hBridge19
def q11EdgeS000G024082F03AtanSeries : QI := ⟨((372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Rat) / (1001 * 2 ^ 494)), ((372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G024082F03AtanShifted : QI := ⟨((372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Rat) / (1001 * 2 ^ 494)), ((372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G024082F03AtanPositive : QI := ⟨((7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G024082F03AtanValue : QI := ⟨((1719098966255 : Rat) / 1099511627776), ((1719098966257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6080718c8413706e : q11EdgeS000G024082F03AtanSeries.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f9b6c8662e596a6 : q11EdgeS000G024082F03AtanSeries.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanSeries_exact : atser q11EdgeS000G024082F03AtanRatio = q11EdgeS000G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082F03AtanRatio q11EdgeS000G024082F03AtanDown q11EdgeS000G024082F03AtanUp q11EdgeS000G024082F03AtanH0 q11EdgeS000G024082F03AtanP6 q11EdgeS000G024082F03AtanSeries
    q11EdgeS000G024082F03AtanDown_exact q11EdgeS000G024082F03AtanUp_exact q11EdgeS000G024082F03AtanH0_exact q11EdgeS000G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03AtanDown = N3.frac (2002500405) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G024082F03AtanUp = N3.frac (8010001621) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082F03AtanH0 = N3.frac (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ccdb70f8eaa771bd
  have hBridge7 : q11EdgeS000G024082F03AtanP6 = N3.frac (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_80df60f48475bedb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2002500405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002500405 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (2002500405 : Int) * (189618800383853639866492409563222896784154262216954597270772008128517252673019380682818121611702368539452000753426577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (379711724564281069293375196079779723915542107671927778901332840940019090527208642390192465068773245739711889986797025580263685 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) = N3.frac (379711724564281069293375196079779723915542107671927778901332840940019090527208642390192465068773245739711889986797025580263685) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2002500405 : Int) * (4157874255967314909569592021210714553081627996782047425158808153707506532376161762814113837548485318203369140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) = N3.frac (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat)) = N3.frac (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((379711724564281069293375196079779723915542107671927778901332840940019090527208642390192465068773245739711889986797025580263685 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) - ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat))) = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((379711724564281069293375196079779723915542107671927778901332840940019090527208642390192465068773245739711889986797025580263685 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8326144881513621773175646398159224482885354061615388665609720517116584082623409542380776899406946056838800576466064453125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (372972687616878223661224954192320594109515040355051521704263665627145909678083379371505303688150709138086881212907221828438231865175050622192476280705 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) + ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat))) = N3.frac (372972687616878223661224954192320594109515040355051521704263665627145909678083379371505303688150709138086881212907221828438231865175050622192476280705) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8010001621 : Int) * 274877906944 - (2002500405 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G024082F03AtanUp - q11EdgeS000G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((372972687616878223661224954192320594109515040355051521704263665627145909678083379371505303688150709138086881212907221828438231865175050622192476280705 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) + ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F03AtanUp - q11EdgeS000G024082F03AtanDown)) = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082F03AtanSeries.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6080718c8413706e
  have hBridge52 : q11EdgeS000G024082F03AtanSeries.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f9b6c8662e596a6
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) - ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat))) = q11EdgeS000G024082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanH0) + ((q11EdgeS000G024082F03AtanDown * q11EdgeS000G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F03AtanUp - q11EdgeS000G024082F03AtanDown)) = q11EdgeS000G024082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_304a0bcc5cdb61c5 : q11EdgeS000G024082F03AtanShifted.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c487316687ffcee9 : q11EdgeS000G024082F03AtanShifted.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanShifted_exact : atanS q11EdgeS000G024082F03AtanReduced = q11EdgeS000G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082F03AtanReduced q11EdgeS000G024082F03AtanRatio q11EdgeS000G024082F03AtanIndex q11EdgeS000G024082F03AtanSeries q11EdgeS000G024082F03AtanShifted
    q11EdgeS000G024082F03AtanIndex_exact q11EdgeS000G024082F03AtanRatio_exact q11EdgeS000G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03AtanSeries.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6080718c8413706e
  have hBridge5 : q11EdgeS000G024082F03AtanSeries.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f9b6c8662e596a6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082F03AtanSeries.lo) = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082F03AtanSeries.hi) = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082F03AtanShifted.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_304a0bcc5cdb61c5
  have hBridge17 : q11EdgeS000G024082F03AtanShifted.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c487316687ffcee9
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082F03AtanSeries.lo) = q11EdgeS000G024082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082F03AtanSeries.hi) = q11EdgeS000G024082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ba5e30f6c67cfdc : q11EdgeS000G024082F03AtanPositive.lo = N3.frac (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48b64e4f93eeda2f : q11EdgeS000G024082F03AtanPositive.hi = N3.frac (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F03AtanPositive_exact : atanP q11EdgeS000G024082F03AtanMagnitude = q11EdgeS000G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082F03AtanMagnitude q11EdgeS000G024082F03AtanReduced q11EdgeS000G024082F03AtanShifted q11EdgeS000G024082F03AtanPositive
    q11EdgeS000G024082F03AtanReduced_exact q11EdgeS000G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03AtanMagnitude = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (29537915659332526861221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29322730347682526861220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082F03AtanShifted.lo = N3.frac (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_304a0bcc5cdb61c5
  have hBridge24 : q11EdgeS000G024082F03AtanShifted.hi = N3.frac (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c487316687ffcee9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (372972687663442419694498714028472474538052162843883201835336009841019297798391854725202028248119812611013430276991912012622068288309011340928045602689 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F03AtanShifted.hi) = N3.frac (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (372972687616878223661224952910094282356417287286001976387743095262801384189313524867608344052196760414081811686267579319768539111999761846418550499455 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F03AtanShifted.lo) = N3.frac (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082F03AtanPositive.lo = N3.frac (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ba5e30f6c67cfdc
  have hBridge46 : q11EdgeS000G024082F03AtanPositive.hi = N3.frac (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48b64e4f93eeda2f
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F03AtanShifted.hi) = q11EdgeS000G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F03AtanShifted.lo) = q11EdgeS000G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082F03AtanValue_exact : atanI q11EdgeS000G024082F03AtanArgument = q11EdgeS000G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082F03AtanArgument q11EdgeS000G024082F03AtanMagnitude q11EdgeS000G024082F03AtanPositive q11EdgeS000G024082F03AtanValue
    q11EdgeS000G024082F03AtanMagnitude_exact q11EdgeS000G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03AtanArgument = N3.frac (29537915659332526861221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (29537915659332526861221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29537915659332526861221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F03AtanPositive.lo = N3.frac (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ba5e30f6c67cfdc
  have hBridge10 : q11EdgeS000G024082F03AtanPositive.hi = N3.frac (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48b64e4f93eeda2f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719098966255 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2967682413054555122677509360819973280656669287199239729721690382981023336915624653563317190035850591598581053444285971247930077602639925835476407085709442032894738432 rfl
  have hInt13 : (7634016157658042349120296702856884527293335659978418944861890725241238407432623968670019760252511781273518985535727416061889482800397310038711128912051688347751869007 : Int) * 1099511627776 < ((1719098966255 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1914927428924051476717770056403400894428247495312691710918959799183034648332165011656099074286892319543585756012789074874481521858246907901393071314290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G024082F03AtanPositive.lo) = N3.frac (1719098966255) 1099511627776 := root129_rdn_cert (1719098966255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719098966257 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2967682439896986732873762461448794279277942837394517461583954441074827242874422076493563011315436914925290693996812926172628311746447199224993440118469607343075098623 rfl
  have hInt17 : (7634016157662483056926813649268160978581559889892855482165651730603289366516575809082945160747362165699329546718669668815389845615870136583725719019878774188799497649 : Int) * 1099511627776 ≤ (1719098966257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1914927402081619866521516955774579895806973945117413979056695741089230742373367588725853253007305996216876115460262119949783287714439634511876038281530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G024082F03AtanPositive.hi) = N3.frac (1719098966257) 1099511627776 := root129_rup_cert (1719098966257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082F03AtanValue.lo = N3.frac (1719098966255) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082F03AtanValue.hi = N3.frac (1719098966257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719098966255 : Int) * 1099511627776 = (1719098966255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082F03AtanPositive.lo) = q11EdgeS000G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719098966257 : Int) * 1099511627776 = (1719098966257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082F03AtanPositive.hi) = q11EdgeS000G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082F03 : EV := ⟨⟨((5112070278255 : Rat) / 1099511627776), ((2556035139131 : Rat) / 549755813888)⟩, ⟨((61019810013 : Rat) / 34359738368), ((1952633920417 : Rat) / 1099511627776)⟩, ⟨((1719098966255 : Rat) / 1099511627776), ((1719098966257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082F03AtU_exact : edge q11EdgeS000G024082F03U q11EdgeS000G024082Y = q11EdgeS000G024082F03 := by
  refine q11Edge082_exact q11EdgeS000G024082F03U q11EdgeS000G024082Y q11EdgeS000G024082F03LogArgument q11EdgeS000G024082F03AtanArgument q11EdgeS000G024082F03LogValue q11EdgeS000G024082F03AtanValue q11EdgeS000G024082F03
    q11EdgeS000G024082F03LogArgument_exact q11EdgeS000G024082F03AtanArgument_exact q11EdgeS000G024082F03LogValue_exact q11EdgeS000G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F03U = N3.frac (29537915659332526861221) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (29537915659332526861221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29537915659332526861221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082F03LogValue.lo = N3.frac (61019810013) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G024082F03LogValue.hi = N3.frac (1952633920417) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (61019810013 : Int) * (34359738368 : Int) = (61019810013 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) = N3.frac (61019810013) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952633920417 : Int) * (1099511627776 : Int) = (1952633920417 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) = N3.frac (1952633920417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082F03AtanValue.lo = N3.frac (1719098966255) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082F03AtanValue.hi = N3.frac (1719098966257) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((61019810013 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (26660071645 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (26660071645) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34371874048156417724275228672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29537915659332526861221 : Int) * (26660071645 : Int) * (34371874048156417724275228672000 : Int) = (157496589544354515799807766435709 : Int) * 5001765973888747645000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (157496589544354515799807766435709) (34371874048156417724275228672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1719098966255 : Int) * (8592968512039104431068807168 : Int) = (578007573141835950579296875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.lo) = N3.frac (578007573141835950579296875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34371874048156417724275228672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34371874048156417724275228672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((157496589544354515799807766435709 : Int) * 8592968512039104431068807168 + (578007573141835950579296875 : Int) * 34371874048156417724275228672000) * (34371874048156417724275228672000 : Int) = (159808619836921859602124953935709 : Int) * 34371874048156417724275228672000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.lo)) = N3.frac (159808619836921859602124953935709) (34371874048156417724275228672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952633920417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853122292641 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (853122292641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (323499991041472166816708034560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29537915659332526861221 : Int) * (853122292641 : Int) * (323499991041472166816708034560000 : Int) = (1482320842772132967272269126857333 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (1482320842772132967272269126857333) (323499991041472166816708034560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1719098966257 : Int) * (8592968512039104431068807168 : Int) = (578007573142508404678203125 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.hi) = N3.frac (578007573142508404678203125) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (323499991041472166816708034560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1482320842772132967272269126857333 : Int) * 8592968512039104431068807168 + (578007573142508404678203125 : Int) * 323499991041472166816708034560000) * (5499499847705026835884036587520000 : Int) = (25569379173937465822622625156574661 : Int) * 323499991041472166816708034560000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.hi)) = N3.frac (25569379173937465822622625156574661) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34371874048156417724275228672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5112070278255 : Int) * 34371874048156417724275228672000 ≤ (159808619836921859602124953935709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25125890949661704925626115293184 rfl
  have hInt80 : (159808619836921859602124953935709 : Int) * 1099511627776 < ((5112070278255 : Int)+1) * 34371874048156417724275228672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9245983098494712798649113378815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.lo))) = N3.frac (5112070278255) 1099511627776 := root129_rdn_cert (5112070278255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5112070278262 : Int)-1) * 5499499847705026835884036587520000 < (25569379173937465822622625156574661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3973622697990173380421104682663935 rfl
  have hInt84 : (25569379173937465822622625156574661 : Int) * 1099511627776 ≤ (5112070278262 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1525877149714853455462931904856064 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.hi))) = N3.frac (5112070278262) 1099511627776 := root129_rup_cert (5112070278262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082F03.g.lo = N3.frac (5112070278255) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5112070278255 : Int) * 1099511627776 = (5112070278255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.lo))) = q11EdgeS000G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082F03.g.hi = N3.frac (2556035139131) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5112070278262 : Int) * 549755813888 = (2556035139131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F03AtanValue.hi))) = q11EdgeS000G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082F03.l.lo = N3.frac (61019810013) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61019810013 : Int) * 34359738368 = (61019810013 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.lo) = q11EdgeS000G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082F03.l.hi = N3.frac (1952633920417) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952633920417 : Int) * 1099511627776 = (1952633920417 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F03LogValue.hi) = q11EdgeS000G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082F03.a.lo = N3.frac (1719098966255) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719098966255 : Int) * 1099511627776 = (1719098966255 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082F03AtanValue.lo = q11EdgeS000G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082F03.a.hi = N3.frac (1719098966257) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719098966257 : Int) * 1099511627776 = (1719098966257 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082F03AtanValue.hi = q11EdgeS000G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082F03_exact : edge (q11EdgeS000G024082X + frequencyEdge 3) q11EdgeS000G024082Y = q11EdgeS000G024082F03 := by
  rw [q11EdgeS000G024082F03U_exact]
  exact q11EdgeS000G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
