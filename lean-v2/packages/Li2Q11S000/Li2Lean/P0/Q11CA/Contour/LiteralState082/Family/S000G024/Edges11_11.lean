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
def q11EdgeS000G024082F02U : Rat := ((24536149685443779216221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082F02LogArgument : Rat := ((602068946104852773403500312073519725069520841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082F02AtanArgument : Rat := ((24536149685443779216221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082F02U_exact : q11EdgeS000G024082X + frequencyEdge 2 = q11EdgeS000G024082F02U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 2 + (5 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (24536149685443779216221 : Int) * 5001765973888747645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G024082X + frequencyEdge 2) = N3.frac (24536149685443779216221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082F02U = N3.frac (24536149685443779216221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24536149685443779216221 : Int) * 5001765973888747645000 = (24536149685443779216221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X + frequencyEdge 2) = q11EdgeS000G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082F02LogArgument_exact : q11EdgeS000G024082F02U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082F02LogArgument := by
  have hBridge1 : q11EdgeS000G024082F02U = N3.frac (24536149685443779216221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24536149685443779216221 : Int) * (24536149685443779216221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (602022641386502865777777812073519725069520841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082F02U * q11EdgeS000G024082F02U) = N3.frac (602022641386502865777777812073519725069520841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02U ^ 2) = (q11EdgeS000G024082F02U * q11EdgeS000G024082F02U) := pow_two q11EdgeS000G024082F02U
  have hBridge8 : (q11EdgeS000G024082F02U ^ 2) = N3.frac (602022641386502865777777812073519725069520841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602022641386502865777777812073519725069520841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082F02U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082F02LogArgument = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 = (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082F02U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082F02AtanArgument_exact : q11EdgeS000G024082F02U / q11EdgeS000G024082Y = q11EdgeS000G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G024082F02U = N3.frac (24536149685443779216221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24536149685443779216221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (24536149685443779216221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082F02U / q11EdgeS000G024082Y) = N3.frac (24536149685443779216221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082F02AtanArgument = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24536149685443779216221 : Int) * 215185311650000000000 = (24536149685443779216221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082F02U / q11EdgeS000G024082Y) = q11EdgeS000G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082F02LogK : Int := 5
def q11EdgeS000G024082F02LogDown : Rat := ((413446523471 : Rat) / 549755813888)
def q11EdgeS000G024082F02LogUp : Rat := ((826893046943 : Rat) / 1099511627776)
def q11EdgeS000G024082F02LogY : Rat := ((-136309290417 : Rat) / 963202337359)
theorem q11EdgeS000G024082F02LogK_exact : logRed q11EdgeS000G024082F02LogArgument = q11EdgeS000G024082F02LogK := by
  have hBridge1 : q11EdgeS000G024082F02LogArgument = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2034737429110385429032693372682250528959239 : Int) * 602068946104852773403500312073519725069520841 + (48967492547962826600904440047133393976453606 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082F02LogArgument.num = (602068946104852773403500312073519725069520841 : Int) ∧ q11EdgeS000G024082F02LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-2034737429110385429032693372682250528959239) (48967492547962826600904440047133393976453606) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602068946104852773403500312073519725069520841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602068946104852773403500312073519725069520841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602068946104852773403500312073519725069520841 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (602068946104852773403500312073519725069520841 : Int) * 1 * (400282605720820035015674232743888736400000000 : Int) = (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082F02LogArgument / pow2z (4 : Int)) = N3.frac (602068946104852773403500312073519725069520841) (400282605720820035015674232743888736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400282605720820035015674232743888736400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400282605720820035015674232743888736399999999 rfl
  have hInt41 : (4 : Int) * 400282605720820035015674232743888736400000000 < (602068946104852773403500312073519725069520841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205076415431278180147804005245004229608562522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602068946104852773403500312073519725069520841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G024082F02LogDown_exact : rdn (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK) = q11EdgeS000G024082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogArgument = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800565211441640070031348465487777472800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602068946104852773403500312073519725069520841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK) = N3.frac (602068946104852773403500312073519725069520841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800565211441640070031348465487777472800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826893046942 : Int) * 800565211441640070031348465487777472800000000 ≤ (602068946104852773403500312073519725069520841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383249735810713699935213953572326474666479616 rfl
  have hInt18 : (602068946104852773403500312073519725069520841 : Int) * 1099511627776 < ((826893046942 : Int)+1) * 800565211441640070031348465487777472800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417315475630926370096134511915450998133520383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK)) = N3.frac (826893046942) 1099511627776 := root129_rdn_cert (826893046942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F02LogDown = N3.frac (413446523471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826893046942 : Int) * 549755813888 = (413446523471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK)) = q11EdgeS000G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F02LogUp_exact : rup (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK) = q11EdgeS000G024082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogArgument = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800565211441640070031348465487777472800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602068946104852773403500312073519725069520841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (602068946104852773403500312073519725069520841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK) = N3.frac (602068946104852773403500312073519725069520841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800565211441640070031348465487777472800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826893046943 : Int)-1) * 800565211441640070031348465487777472800000000 < (602068946104852773403500312073519725069520841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383249735810713699935213953572326474666479615 rfl
  have hInt18 : (602068946104852773403500312073519725069520841 : Int) * 1099511627776 ≤ (826893046943 : Int) * 800565211441640070031348465487777472800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417315475630926370096134511915450998133520384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK)) = N3.frac (826893046943) 1099511627776 := root129_rup_cert (826893046943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F02LogUp = N3.frac (826893046943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826893046943 : Int) * 1099511627776 = (826893046943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082F02LogArgument / pow2z q11EdgeS000G024082F02LogK)) = q11EdgeS000G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F02LogY_exact : logCoordinate q11EdgeS000G024082F02LogDown = q11EdgeS000G024082F02LogY := by
  have hBridge1 : q11EdgeS000G024082F02LogDown = N3.frac (413446523471) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413446523471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136309290417 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082F02LogDown - (1 : Rat)) = N3.frac (-136309290417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413446523471 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963202337359 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082F02LogDown + (1 : Rat)) = N3.frac (963202337359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136309290417 : Int) * 549755813888 * (963202337359 : Int) = (-136309290417 : Int) * 549755813888 * (963202337359 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082F02LogDown - (1 : Rat)) / (q11EdgeS000G024082F02LogDown + (1 : Rat))) = N3.frac (-136309290417) (963202337359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082F02LogDown = ((q11EdgeS000G024082F02LogDown - (1 : Rat)) / (q11EdgeS000G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082F02LogDown = N3.frac (-136309290417) (963202337359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt23 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136309290417 : Int) * 963202337359 = (-136309290417 : Int) * 963202337359 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082F02LogDown = q11EdgeS000G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082F02LogH0 : Rat := ((266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012 : Rat) / 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385)
def q11EdgeS000G024082F02LogH1 : Rat := ((288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929 : Rat) / 855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755)
def q11EdgeS000G024082F02LogH2 : Rat := ((62382304760583789766713550573992384405198635273568712945717228509210792032 : Rat) / 307443911094735750561767515687362861900986246999594245200944617330926938785)
def q11EdgeS000G024082F02LogH3 : Rat := ((9617996062549343916335283071605563704188633752695 : Rat) / 66276693917653941828208981609249444757941063120397)
def q11EdgeS000G024082F02LogH4 : Rat := ((10372568173518123750348692 : Rat) / 91848115526690243862393219)
def q11EdgeS000G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F02LogP1 : Rat := ((18580222653986048033889 : Rat) / 927758742693840847094881)
def q11EdgeS000G024082F02LogP2 : Rat := ((345224673871696342442393309700170362492464321 : Rat) / 860736284644856387379337423496746035817416404161)
def q11EdgeS000G024082F02LogP3 : Rat := ((6414351306185837708306558928337304394415207576862506486300531374369 : Rat) / 798555613233079871589006534252890550392172070128816221301154850210199841)
def q11EdgeS000G024082F02LogP4 : Rat := ((119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041 : Rat) / 740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921)
def q11EdgeS000G024082F02LogP5 : Rat := ((2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449 : Rat) / 687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401)
def q11EdgeS000G024082F02LogP6 : Rat := ((41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161 : Rat) / 637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281)
theorem q11EdgeS000G024082F02LogH6_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 6 0 = q11EdgeS000G024082F02LogH6 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082F02LogH5_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 5 1 = q11EdgeS000G024082F02LogH5 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927758742693840847094881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH6)) = q11EdgeS000G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 5 0 q11EdgeS000G024082F02LogH6 q11EdgeS000G024082F02LogH5 q11EdgeS000G024082F02LogH6_exact hBridge32
theorem q11EdgeS000G024082F02LogH4_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 4 2 = q11EdgeS000G024082F02LogH4 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH4 = N3.frac (10372568173518123750348692) (91848115526690243862393219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10205346169632249318043691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (1 : Int) * (10205346169632249318043691 : Int) = (18580222653986048033889 : Int) * 927758742693840847094881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH5) = N3.frac (18580222653986048033889) (10205346169632249318043691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10205346169632249318043691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91848115526690243862393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10205346169632249318043691 + (18580222653986048033889 : Int) * 9) * (91848115526690243862393219 : Int) = (10372568173518123750348692 : Int) * 9 * 10205346169632249318043691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH5)) = N3.frac (10372568173518123750348692) (91848115526690243862393219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91848115526690243862393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91848115526690243862393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10372568173518123750348692 : Int) * 91848115526690243862393219 = (10372568173518123750348692 : Int) * 91848115526690243862393219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH5)) = q11EdgeS000G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 4 1 q11EdgeS000G024082F02LogH5 q11EdgeS000G024082F02LogH4 q11EdgeS000G024082F02LogH5_exact hBridge32
theorem q11EdgeS000G024082F02LogH3_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 3 3 = q11EdgeS000G024082F02LogH3 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH3 = N3.frac (9617996062549343916335283071605563704188633752695) (66276693917653941828208981609249444757941063120397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH4 = N3.frac (10372568173518123750348692) (91848115526690243862393219) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91848115526690243862393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9468099131093420261172711658464206393991580445771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (10372568173518123750348692 : Int) * (9468099131093420261172711658464206393991580445771 : Int) = (21413847350846236451795916163051044313864758132 : Int) * 927758742693840847094881 * 91848115526690243862393219 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH4) = N3.frac (21413847350846236451795916163051044313864758132) (9468099131093420261172711658464206393991580445771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9468099131093420261172711658464206393991580445771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66276693917653941828208981609249444757941063120397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9468099131093420261172711658464206393991580445771 + (21413847350846236451795916163051044313864758132 : Int) * 7) * (66276693917653941828208981609249444757941063120397 : Int) = (9617996062549343916335283071605563704188633752695 : Int) * 7 * 9468099131093420261172711658464206393991580445771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH4)) = N3.frac (9617996062549343916335283071605563704188633752695) (66276693917653941828208981609249444757941063120397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66276693917653941828208981609249444757941063120397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66276693917653941828208981609249444757941063120397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9617996062549343916335283071605563704188633752695 : Int) * 66276693917653941828208981609249444757941063120397 = (9617996062549343916335283071605563704188633752695 : Int) * 66276693917653941828208981609249444757941063120397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH4)) = q11EdgeS000G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 3 2 q11EdgeS000G024082F02LogH4 q11EdgeS000G024082F02LogH3 q11EdgeS000G024082F02LogH4_exact hBridge32
theorem q11EdgeS000G024082F02LogH2_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 2 4 = q11EdgeS000G024082F02LogH2 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH2 = N3.frac (62382304760583789766713550573992384405198635273568712945717228509210792032) (307443911094735750561767515687362861900986246999594245200944617330926938785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH3 = N3.frac (9617996062549343916335283071605563704188633752695) (66276693917653941828208981609249444757941063120397) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66276693917653941828208981609249444757941063120397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61488782218947150112353503137472572380197249399918849040188923466185387757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (9617996062549343916335283071605563704188633752695 : Int) * (61488782218947150112353503137472572380197249399918849040188923466185387757 : Int) = (178704508327327930872009487303962405000277174729972781105661008605080855 : Int) * 927758742693840847094881 * 66276693917653941828208981609249444757941063120397 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH3) = N3.frac (178704508327327930872009487303962405000277174729972781105661008605080855) (61488782218947150112353503137472572380197249399918849040188923466185387757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61488782218947150112353503137472572380197249399918849040188923466185387757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307443911094735750561767515687362861900986246999594245200944617330926938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61488782218947150112353503137472572380197249399918849040188923466185387757 + (178704508327327930872009487303962405000277174729972781105661008605080855 : Int) * 5) * (307443911094735750561767515687362861900986246999594245200944617330926938785 : Int) = (62382304760583789766713550573992384405198635273568712945717228509210792032 : Int) * 5 * 61488782218947150112353503137472572380197249399918849040188923466185387757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH3)) = N3.frac (62382304760583789766713550573992384405198635273568712945717228509210792032) (307443911094735750561767515687362861900986246999594245200944617330926938785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307443911094735750561767515687362861900986246999594245200944617330926938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307443911094735750561767515687362861900986246999594245200944617330926938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62382304760583789766713550573992384405198635273568712945717228509210792032 : Int) * 307443911094735750561767515687362861900986246999594245200944617330926938785 = (62382304760583789766713550573992384405198635273568712945717228509210792032 : Int) * 307443911094735750561767515687362861900986246999594245200944617330926938785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH3)) = q11EdgeS000G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 2 3 q11EdgeS000G024082F02LogH3 q11EdgeS000G024082F02LogH2 q11EdgeS000G024082F02LogH3_exact hBridge32
theorem q11EdgeS000G024082F02LogH1_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 1 5 = q11EdgeS000G024082F02LogH1 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH1 = N3.frac (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929) (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH2 = N3.frac (62382304760583789766713550573992384405198635273568712945717228509210792032) (307443911094735750561767515687362861900986246999594245200944617330926938785) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307443911094735750561767515687362861900986246999594245200944617330926938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (62382304760583789766713550573992384405198635273568712945717228509210792032 : Int) * (285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585 : Int) = (1159077112120460621086718748500266867895495172134651471448078041527884472019499740906214067172448 : Int) * 927758742693840847094881 * 307443911094735750561767515687362861900986246999594245200944617330926938785 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH2) = N3.frac (1159077112120460621086718748500266867895495172134651471448078041527884472019499740906214067172448) (285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585 + (1159077112120460621086718748500266867895495172134651471448078041527884472019499740906214067172448 : Int) * 3) * (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 : Int) = (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929 : Int) * 3 * 285233776406129026471745959790110155705435428029301834891645071234729774488974661208677229773859585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH2)) = N3.frac (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929) (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929 : Int) * 855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 = (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929 : Int) * 855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH2)) = q11EdgeS000G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 1 4 q11EdgeS000G024082F02LogH2 q11EdgeS000G024082F02LogH1 q11EdgeS000G024082F02LogH2_exact hBridge32
theorem q11EdgeS000G024082F02LogH0_exact : hsum (q11EdgeS000G024082F02LogY ^ 2) 0 6 = q11EdgeS000G024082F02LogH0 := by
  have hBridge1 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt2 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge6 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge8 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F02LogH0 = N3.frac (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012) (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F02LogH1 = N3.frac (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929) (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755) := rfl
  have hInt19 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18580222653986048033889 : Int) * (288711007742490408335006116035610956309121913545705789305989305359313427905033160431395871975376929 : Int) * (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) = (1788104935504053865709298391200526267959814875726049000101378756765621764683263772148093242979437361682841270820046915627 : Int) * 927758742693840847094881 * 855701329218387079415237879370330467116306284087905504674935213704189323466923983626031689321578755 := rfl
  have hBridge23 : ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH1) = N3.frac (1788104935504053865709298391200526267959814875726049000101378756765621764683263772148093242979437361682841270820046915627) (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 + (1788104935504053865709298391200526267959814875726049000101378756765621764683263772148093242979437361682841270820046915627 : Int) * 1) * (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) = (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012 : Int) * 1 * 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH1)) = N3.frac (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012) (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012 : Int) * 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 = (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012 : Int) * 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F02LogY ^ 2) * q11EdgeS000G024082F02LogH1)) = q11EdgeS000G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 0 5 q11EdgeS000G024082F02LogH1 q11EdgeS000G024082F02LogH0 q11EdgeS000G024082F02LogH1_exact hBridge32
theorem q11EdgeS000G024082F02LogP0_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F02LogP0 := by
  have hBridge1 : q11EdgeS000G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082F02LogP1_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F02LogP1 := by
  have hBridge1 : q11EdgeS000G024082F02LogP1 = N3.frac (18580222653986048033889) (927758742693840847094881) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18580222653986048033889 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 1 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP0 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18580222653986048033889 : Int) * 927758742693840847094881 = (18580222653986048033889 : Int) * 927758742693840847094881 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP0 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 0 q11EdgeS000G024082F02LogP0 q11EdgeS000G024082F02LogP1 q11EdgeS000G024082F02LogP0_exact hBridge19
theorem q11EdgeS000G024082F02LogP2_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F02LogP2 := by
  have hBridge1 : q11EdgeS000G024082F02LogP2 = N3.frac (345224673871696342442393309700170362492464321) (860736284644856387379337423496746035817416404161) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP1 = N3.frac (18580222653986048033889) (927758742693840847094881) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860736284644856387379337423496746035817416404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18580222653986048033889 : Int) * (18580222653986048033889 : Int) * (860736284644856387379337423496746035817416404161 : Int) = (345224673871696342442393309700170362492464321 : Int) * 927758742693840847094881 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP1 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (345224673871696342442393309700170362492464321) (860736284644856387379337423496746035817416404161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860736284644856387379337423496746035817416404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860736284644856387379337423496746035817416404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (345224673871696342442393309700170362492464321 : Int) * 860736284644856387379337423496746035817416404161 = (345224673871696342442393309700170362492464321 : Int) * 860736284644856387379337423496746035817416404161 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP1 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 1 q11EdgeS000G024082F02LogP1 q11EdgeS000G024082F02LogP2 q11EdgeS000G024082F02LogP1_exact hBridge19
theorem q11EdgeS000G024082F02LogP3_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F02LogP3 := by
  have hBridge1 : q11EdgeS000G024082F02LogP3 = N3.frac (6414351306185837708306558928337304394415207576862506486300531374369) (798555613233079871589006534252890550392172070128816221301154850210199841) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP2 = N3.frac (345224673871696342442393309700170362492464321) (860736284644856387379337423496746035817416404161) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (860736284644856387379337423496746035817416404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798555613233079871589006534252890550392172070128816221301154850210199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345224673871696342442393309700170362492464321 : Int) * (18580222653986048033889 : Int) * (798555613233079871589006534252890550392172070128816221301154850210199841 : Int) = (6414351306185837708306558928337304394415207576862506486300531374369 : Int) * 860736284644856387379337423496746035817416404161 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP2 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (6414351306185837708306558928337304394415207576862506486300531374369) (798555613233079871589006534252890550392172070128816221301154850210199841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798555613233079871589006534252890550392172070128816221301154850210199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798555613233079871589006534252890550392172070128816221301154850210199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6414351306185837708306558928337304394415207576862506486300531374369 : Int) * 798555613233079871589006534252890550392172070128816221301154850210199841 = (6414351306185837708306558928337304394415207576862506486300531374369 : Int) * 798555613233079871589006534252890550392172070128816221301154850210199841 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP2 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 2 q11EdgeS000G024082F02LogP2 q11EdgeS000G024082F02LogP3 q11EdgeS000G024082F02LogP2_exact hBridge19
theorem q11EdgeS000G024082F02LogP4_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F02LogP4 := by
  have hBridge1 : q11EdgeS000G024082F02LogP4 = N3.frac (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041) (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP3 = N3.frac (6414351306185837708306558928337304394415207576862506486300531374369) (798555613233079871589006534252890550392172070128816221301154850210199841) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (798555613233079871589006534252890550392172070128816221301154850210199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6414351306185837708306558928337304394415207576862506486300531374369 : Int) * (18580222653986048033889 : Int) * (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 : Int) = (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041 : Int) * 798555613233079871589006534252890550392172070128816221301154850210199841 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP3 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041) (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041 : Int) * 740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 = (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041 : Int) * 740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP3 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 3 q11EdgeS000G024082F02LogP3 q11EdgeS000G024082F02LogP4 q11EdgeS000G024082F02LogP3_exact hBridge19
theorem q11EdgeS000G024082F02LogP5_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F02LogP5 := by
  have hBridge1 : q11EdgeS000G024082F02LogP5 = N3.frac (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449) (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP4 = N3.frac (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041) (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119180075449819099309797016784704306649040004353245216906207657576085266055829511457991041 : Int) * (18580222653986048033889 : Int) * (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 : Int) = (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449 : Int) * 740866951704231237588950544909377027806325787089095675043233951259038375296038081061499298113921 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP4 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449) (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449 : Int) * 687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 = (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449 : Int) * 687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP4 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 4 q11EdgeS000G024082F02LogP4 q11EdgeS000G024082F02LogP5 q11EdgeS000G024082F02LogP4_exact hBridge19
theorem q11EdgeS000G024082F02LogP6_exact : (q11EdgeS000G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F02LogP6 := by
  have hBridge1 : q11EdgeS000G024082F02LogP6 = N3.frac (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161) (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281) := rfl
  have hBridge2 : q11EdgeS000G024082F02LogP5 = N3.frac (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449) (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401) := rfl
  have hBridge3 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hInt4 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge8 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge10 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge9.trans hBridge8
  have hInt11 : (687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2214392337776495272823983996250130367623386823566902239466443542784305935502110483517460357339387236795826388449 : Int) * (18580222653986048033889 : Int) * (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 : Int) = (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161 : Int) * 687345791616536082417693963262562983296006743738969483242883330872609452298881150920026371446483040909846564035433938401 * 927758742693840847094881 := rfl
  have hBridge15 : (q11EdgeS000G024082F02LogP5 * (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161) (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161 : Int) * 637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 = (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161 : Int) * 637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 := rfl
  have hBridge19 : (q11EdgeS000G024082F02LogP5 * (q11EdgeS000G024082F02LogY ^ 2)) = q11EdgeS000G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02LogY ^ 2) 5 q11EdgeS000G024082F02LogP5 q11EdgeS000G024082F02LogP6 q11EdgeS000G024082F02LogP5_exact hBridge19
def q11EdgeS000G024082F02LogPositive : QI := ⟨((3497315455757 : Rat) / 1099511627776), ((437164431975 : Rat) / 137438953472)⟩
theorem q11EdgeS000G024082F02LogPositive_exact : logPos q11EdgeS000G024082F02LogArgument q11EdgeS000G024082F02LogK = q11EdgeS000G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082F02LogArgument q11EdgeS000G024082F02LogK q11EdgeS000G024082F02LogDown q11EdgeS000G024082F02LogUp q11EdgeS000G024082F02LogY q11EdgeS000G024082F02LogH0 q11EdgeS000G024082F02LogP6 q11EdgeS000G024082F02LogPositive
    q11EdgeS000G024082F02LogDown_exact q11EdgeS000G024082F02LogUp_exact q11EdgeS000G024082F02LogY_exact q11EdgeS000G024082F02LogH0_exact q11EdgeS000G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02LogDown = N3.frac (413446523471) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082F02LogUp = N3.frac (826893046943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082F02LogY = N3.frac (-136309290417) (963202337359) := rfl
  have hBridge7 : q11EdgeS000G024082F02LogH0 = N3.frac (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012) (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385) := rfl
  have hBridge8 : q11EdgeS000G024082F02LogP6 = N3.frac (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161) (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413446523471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413446523470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963202337359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963202337358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136309290417 : Int) * 1 < (0 : Int) * 963202337359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136309290416 rfl
  have hBridge16 : q11EdgeS000G024082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082F02LogY) = N3.frac (136309290417) (963202337359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136309290417) (963202337359))
  have hInt18 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136309290417 : Int) * (266416234707870445596521474247287274836922411215229300048611461142720260899752506876358246249875408111973768424462113200012 : Int) * (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) = (-36315007908598747724427444438150467620174553264832588553573811874497766728374374183233305699407068154401430055255910715193964915885004 : Int) * 963202337359 * 264628129772366391730812175856086748568962596339503251048510082385954639135069243104210153006895970750290927153642066284385 := rfl
  have hBridge22 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0) = N3.frac (-36315007908598747724427444438150467620174553264832588553573811874497766728374374183233305699407068154401430055255910715193964915885004) (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36315007908598747724427444438150467620174553264832588553573811874497766728374374183233305699407068154401430055255910715193964915885004 : Int) * (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) = (-72630015817197495448854888876300935240349106529665177107147623748995533456748748366466611398814136308802860110511821430387929831770008 : Int) * 1 * 254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) = N3.frac (-72630015817197495448854888876300935240349106529665177107147623748995533456748748366466611398814136308802860110511821430387929831770008) (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614225526657736899286848823488712843373281813416636152434551688537438410335073834553049677204183828763863225538517198592157887079811447029841057888238372879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136309290417 : Int) * (41143902679167962329994982274521331382985711829474444609764297830266693551452354655667228938749204472609890754457832421648120030148161 : Int) * (614225526657736899286848823488712843373281813416636152434551688537438410335073834553049677204183828763863225538517198592157887079811447029841057888238372879 : Int) = (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 963202337359 * 637691067426060248523767020582592796371227034844046113361474468516233548276519589384861661330269895666061214087773982149969625216941673156425281 := rfl
  have hBridge32 : ((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) = N3.frac (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137) (614225526657736899286848823488712843373281813416636152434551688537438410335073834553049677204183828763863225538517198592157887079811447029841057888238372879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963202337359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136309290417 : Int) * (-136309290417 : Int) * (927758742693840847094881 : Int) = (18580222653986048033889 : Int) * 963202337359 * 963202337359 := rfl
  have hBridge37 : (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) = N3.frac (18580222653986048033889) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082F02LogY ^ 2) = (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogY) := pow_two q11EdgeS000G024082F02LogY
  have hBridge39 : (q11EdgeS000G024082F02LogY ^ 2) = N3.frac (18580222653986048033889) (927758742693840847094881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927758742693840847094881 - (18580222653986048033889 : Int) * 1) * (927758742693840847094881 : Int) = (909178520039854799060992 : Int) * 1 * 927758742693840847094881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2)) = N3.frac (909178520039854799060992) (927758742693840847094881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (614225526657736899286848823488712843373281813416636152434551688537438410335073834553049677204183828763863225538517198592157887079811447029841057888238372879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927758742693840847094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (601924433151546479312083137809401367658837160869110742304060833399097965476186161401874801452750876342165525707466942890384385962825848868808833554425315328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909178520039854799060992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 927758742693840847094881 * (601924433151546479312083137809401367658837160869110742304060833399097965476186161401874801452750876342165525707466942890384385962825848868808833554425315328 : Int) = (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 614225526657736899286848823488712843373281813416636152434551688537438410335073834553049677204183828763863225538517198592157887079811447029841057888238372879 * (909178520039854799060992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))) = N3.frac (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137) (601924433151546479312083137809401367658837160869110742304060833399097965476186161401874801452750876342165525707466942890384385962825848868808833554425315328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (601924433151546479312083137809401367658837160869110742304060833399097965476186161401874801452750876342165525707466942890384385962825848868808833554425315328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * (300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 : Int) = (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 1 * 601924433151546479312083137809401367658837160869110742304060833399097965476186161401874801452750876342165525707466942890384385962825848868808833554425315328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2)))) = N3.frac (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137) (300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G024082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G024082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826893046943 : Int) * 549755813888 - (413446523471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826893046942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413446523471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826893046942 : Int) = (1 : Int) * 1099511627776 * (413446523471 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) / q11EdgeS000G024082F02LogDown) = N3.frac (1) (826893046942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72630015817197495448854888876300935240349106529665177107147623748995533456748748366466611398814136308802860110511821430387929831770008 : Int) * 300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 - (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215) * (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) = (-33016825147734626102029493915197031478761696709882184219116804142550334176532754874584776913630708643660825491828401300836699600225382167514882131899531321713 : Int) * 254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 * 300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) = N3.frac (-33016825147734626102029493915197031478761696709882184219116804142550334176532754874584776913630708643660825491828401300836699600225382167514882131899531321713) (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33016825147734626102029493915197031478761696709882184219116804142550334176532754874584776913630708643660825491828401300836699600225382167514882131899531321713 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) * (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Int) = (7029715828148087067098322516762348394537997165517521647237448520592987300567944830774938764028472622255398274657818711863713133470746141353243461554536143377616949284914963 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogK : Rat) * L2.lo)) = N3.frac (7029715828148087067098322516762348394537997165517521647237448520592987300567944830774938764028472622255398274657818711863713133470746141353243461554536143377616949284914963) (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72630015817197495448854888876300935240349106529665177107147623748995533456748748366466611398814136308802860110511821430387929831770008 : Int) * 300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 + (5608296179183490153161402029010495379144895646325304450792141906863905703867260142897826344321592017184696920796035916942751990971540473287473137 : Int) * 254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215) * (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) = (-33016825143416238044058206497262751916423615267940614571446319715440384908247547482606986603599382358533199638596184671823751944179463134466795967468177006223 : Int) * 254890433127684085123655297323999303028691321196054748914904278848629163967448069064286212189781221072039517963639239154786040403839215 * 300962216575773239656041568904700683829418580434555371152030416699548982738093080700937400726375438171082762853733471445192192981412924434404416777212657664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) = N3.frac (-33016825143416238044058206497262751916423615267940614571446319715440384908247547482606986603599382358533199638596184671823751944179463134466795967468177006223) (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826893046942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-33016825143416238044058206497262751916423615267940614571446319715440384908247547482606986603599382358533199638596184671823751944179463134466795967468177006223 : Int) * 826893046942 + (1 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) * (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) = (-33016825143276110546541831695621052125321697402668931630746660611336064221575505653016969187252571657357029796689067130745552257867510657614082487625960988303 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 * 826893046942 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) / q11EdgeS000G024082F02LogDown)) = N3.frac (-33016825143276110546541831695621052125321697402668931630746660611336064221575505653016969187252571657357029796689067130745552257867510657614082487625960988303) (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-33016825143276110546541831695621052125321697402668931630746660611336064221575505653016969187252571657357029796689067130745552257867510657614082487625960988303 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640) * (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Int) = (7029715828233126502600699349466593825289375784279629523151865297222450287407714342450095157425784141242159371450757075674643035754439615978502758272423835122349395999242477 : Int) * 115870453381672697267576004028309763274326153467303817893531710429326358354165836069860899279654543695866863698687386506398994297843975907245700459226873200640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) / q11EdgeS000G024082F02LogDown)) + ((q11EdgeS000G024082F02LogK : Rat) * L2.hi)) = N3.frac (7029715828233126502600699349466593825289375784279629523151865297222450287407714342450095157425784141242159371450757075674643035754439615978502758272423835122349395999242477) (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497315455757 : Int) * 2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 ≤ (7029715828148087067098322516762348394537997165517521647237448520592987300567944830774938764028472622255398274657818711863713133470746141353243461554536143377616949284914963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1108595147922522180497629213541479576748790159584397197533623679515047795904040628273973793834693317980442092026991008131069582811582674705129633195564952064090169868812288 rfl
  have hInt115 : (7029715828148087067098322516762348394537997165517521647237448520592987300567944830774938764028472622255398274657818711863713133470746141353243461554536143377616949284914963 : Int) * 1099511627776 < ((3497315455757 : Int)+1) * 2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101458360486457183279073744151806618516524962396342737264268136229854974217835822643478050946315282175709940800145727907119242754594233926113127638687847935909830131187711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogK : Rat) * L2.lo))) = N3.frac (3497315455757) 1099511627776 := root129_rdn_cert (3497315455757 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497315455800 : Int)-1) * 2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 < (7029715828233126502600699349466593825289375784279629523151865297222450287407714342450095157425784141242159371450757075674643035754439615978502758272423835122349395999242477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1788195949115904545472230541682051246813319791963534473566010879166973325393072333392403256321155840256810329080875654703570935680353452554603884763037312537517949192241151 rfl
  have hInt119 : (7029715828233126502600699349466593825289375784279629523151865297222450287407714342450095157425784141242159371450757075674643035754439615978502758272423835122349395999242477 : Int) * 1099511627776 ≤ (3497315455800 : Int) * 2210053508408979363776702957693286195265315121980739934797891815744902770121876450917451844781008600156152032827136736038188825566176908631242760834252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421857559293074818304472416011234948451995330017205461231880936577929444728804117525048588459852759899341703746261081334617889885823456076638876071215487462482050807758848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) / q11EdgeS000G024082F02LogDown)) + ((q11EdgeS000G024082F02LogK : Rat) * L2.hi))) = N3.frac (3497315455800) 1099511627776 := root129_rup_cert (3497315455800 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082F02LogPositive.lo = N3.frac (3497315455757) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G024082F02LogPositive.hi = N3.frac (437164431975) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497315455757 : Int) * 1099511627776 = (3497315455757 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogK : Rat) * L2.lo))) = q11EdgeS000G024082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497315455800 : Int) * 137438953472 = (437164431975 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082F02LogY * q11EdgeS000G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F02LogY) * q11EdgeS000G024082F02LogP6) / ((1 : Rat) - (q11EdgeS000G024082F02LogY ^ 2))))) + ((q11EdgeS000G024082F02LogUp - q11EdgeS000G024082F02LogDown) / q11EdgeS000G024082F02LogDown)) + ((q11EdgeS000G024082F02LogK : Rat) * L2.hi))) = q11EdgeS000G024082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082F02LogValue : QI := ⟨((3497315455757 : Rat) / 1099511627776), ((437164431975 : Rat) / 137438953472)⟩
theorem q11EdgeS000G024082F02LogValue_exact : logI q11EdgeS000G024082F02LogArgument = q11EdgeS000G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082F02LogArgument q11EdgeS000G024082F02LogK q11EdgeS000G024082F02LogPositive q11EdgeS000G024082F02LogValue q11EdgeS000G024082F02LogK_exact q11EdgeS000G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02LogArgument = N3.frac (602068946104852773403500312073519725069520841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (602068946104852773403500312073519725069520841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602068946104852773403500312073519725069520840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F02LogPositive.lo = N3.frac (3497315455757) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082F02LogPositive.hi = N3.frac (437164431975) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G024082F02LogValue.lo = N3.frac (3497315455757) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082F02LogValue.hi = N3.frac (437164431975) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497315455757 : Int) * 1099511627776 = (3497315455757 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082F02LogPositive.lo = q11EdgeS000G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437164431975 : Int) * 137438953472 = (437164431975 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G024082F02LogPositive.hi = q11EdgeS000G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082F02AtanMagnitude : Rat := ((24536149685443779216221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082F02AtanReduced : Rat := ((215185311650000000000 : Rat) / 24536149685443779216221)
def q11EdgeS000G024082F02AtanRatio : Rat := ((215185311650000000000 : Rat) / 24536149685443779216221)
def q11EdgeS000G024082F02AtanDown : Rat := ((9642863909 : Rat) / 1099511627776)
def q11EdgeS000G024082F02AtanUp : Rat := ((4821431955 : Rat) / 549755813888)
def q11EdgeS000G024082F02AtanIndex : Nat := 0
theorem q11EdgeS000G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082F02AtanArgument = q11EdgeS000G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082F02AtanArgument = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (24536149685443779216221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536149685443779216221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082F02AtanMagnitude = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24536149685443779216221 : Int) * 215185311650000000000 = (24536149685443779216221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082F02AtanArgument = q11EdgeS000G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082F02AtanMagnitude = q11EdgeS000G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G024082F02AtanMagnitude = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (24536149685443779216221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24320964373793779216220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (24536149685443779216221 : Int) = (215185311650000000000 : Int) * 1 * (24536149685443779216221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082F02AtanMagnitude) = N3.frac (215185311650000000000) (24536149685443779216221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082F02AtanReduced = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hInt14 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 24536149685443779216221 = (215185311650000000000 : Int) * 24536149685443779216221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082F02AtanMagnitude) = q11EdgeS000G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082F02AtanIndex_exact : atIdx q11EdgeS000G024082F02AtanReduced = q11EdgeS000G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G024082F02AtanReduced = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24536149685443779216221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24536149685443779216220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 24536149685443779216221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22814667192243779216220 rfl
  have hBridge13 : q11EdgeS000G024082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082F02AtanIndex]
theorem q11EdgeS000G024082F02AtanRatio_exact : (q11EdgeS000G024082F02AtanReduced - (q11EdgeS000G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082F02AtanReduced * ((q11EdgeS000G024082F02AtanIndex : Rat) / 4)) = q11EdgeS000G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G024082F02AtanReduced = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 24536149685443779216221) * (24536149685443779216221 : Int) = (215185311650000000000 : Int) * 24536149685443779216221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082F02AtanReduced - ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (24536149685443779216221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24536149685443779216221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082F02AtanReduced * ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082F02AtanReduced * ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (24536149685443779216221 : Int) = (215185311650000000000 : Int) * 24536149685443779216221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F02AtanReduced - ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F02AtanReduced * ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (24536149685443779216221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082F02AtanRatio = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hInt35 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24536149685443779216221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 24536149685443779216221 = (215185311650000000000 : Int) * 24536149685443779216221 := rfl
  have hBridge38 : ((q11EdgeS000G024082F02AtanReduced - ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F02AtanReduced * ((q11EdgeS000G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082F02AtanDown_exact : rdn q11EdgeS000G024082F02AtanRatio = q11EdgeS000G024082F02AtanDown := by
  have hBridge1 : q11EdgeS000G024082F02AtanRatio = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hInt2 : 0 < (24536149685443779216221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9642863909 : Int) * 24536149685443779216221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18189835137738211732111 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((9642863909 : Int)+1) * 24536149685443779216221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6346314547705567484109 rfl
  have hBridge5 : (rdn q11EdgeS000G024082F02AtanRatio) = N3.frac (9642863909) 1099511627776 := root129_rdn_cert (9642863909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9642863909 : Int) * 1099511627776 = (9642863909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082F02AtanRatio) = q11EdgeS000G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082F02AtanUp_exact : rup q11EdgeS000G024082F02AtanRatio = q11EdgeS000G024082F02AtanUp := by
  have hBridge1 : q11EdgeS000G024082F02AtanRatio = N3.frac (215185311650000000000) (24536149685443779216221) := rfl
  have hInt2 : 0 < (24536149685443779216221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9642863910 : Int)-1) * 24536149685443779216221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18189835137738211732110 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (9642863910 : Int) * 24536149685443779216221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6346314547705567484110 rfl
  have hBridge5 : (rup q11EdgeS000G024082F02AtanRatio) = N3.frac (9642863910) 1099511627776 := root129_rup_cert (9642863910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F02AtanUp = N3.frac (4821431955) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9642863910 : Int) * 549755813888 = (4821431955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082F02AtanRatio) = q11EdgeS000G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082F02AtanH0 : Rat := ((1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G024082F02AtanH1 : Rat := ((352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G024082F02AtanH2 : Rat := ((174908250095178355883496416806680163795093132680434879146625159410102947499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G024082F02AtanH3 : Rat := ((144680006935332790261521948895231770846920374239055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G024082F02AtanH4 : Rat := ((13297347152341613468925407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F02AtanP1 : Rat := ((92984824367494760281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082F02AtanP2 : Rat := ((8646177562653847346354349921989655198961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082F02AtanP3 : Rat := ((803963302113541919158062757861481622359252955768018055268041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082F02AtanP4 : Rat := ((74756386444938824354471961945541439582968537875969578340129556676992536495479521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082F02AtanP5 : Rat := ((6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082F02AtanP6 : Rat := ((646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082F02AtanH6_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 6 0 = q11EdgeS000G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082F02AtanH5_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 5 1 = q11EdgeS000G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-92984824367494760281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH6)) = q11EdgeS000G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 5 0 q11EdgeS000G024082F02AtanH6 q11EdgeS000G024082F02AtanH5 q11EdgeS000G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e51dbe064ba947b : q11EdgeS000G024082F02AtanH4 = N3.frac (13297347152341613468925407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanH4_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 4 2 = q11EdgeS000G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH4 = N3.frac (13297347152341613468925407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e51dbe064ba947b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92984824367494760281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-92984824367494760281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH5) = N3.frac (-92984824367494760281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-92984824367494760281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297347152341613468925407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH5)) = N3.frac (13297347152341613468925407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297347152341613468925407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297347152341613468925407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH5)) = q11EdgeS000G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 4 1 q11EdgeS000G024082F02AtanH5 q11EdgeS000G024082F02AtanH4 q11EdgeS000G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7f236ea0a0d030ac : q11EdgeS000G024082F02AtanH3 = N3.frac (144680006935332790261521948895231770846920374239055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanH3_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 3 3 = q11EdgeS000G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH3 = N3.frac (144680006935332790261521948895231770846920374239055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f236ea0a0d030ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH4 = N3.frac (13297347152341613468925407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e51dbe064ba947b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-92984824367494760281 : Int) * (13297347152341613468925407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1236451489514091520407077668606871288135359367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH4) = N3.frac (-1236451489514091520407077668606871288135359367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1236451489514091520407077668606871288135359367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144680006935332790261521948895231770846920374239055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH4)) = N3.frac (144680006935332790261521948895231770846920374239055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144680006935332790261521948895231770846920374239055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144680006935332790261521948895231770846920374239055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH4)) = q11EdgeS000G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 3 2 q11EdgeS000G024082F02AtanH4 q11EdgeS000G024082F02AtanH3 q11EdgeS000G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d52588c6828a67e : q11EdgeS000G024082F02AtanH2 = N3.frac (174908250095178355883496416806680163795093132680434879146625159410102947499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanH2_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 2 4 = q11EdgeS000G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH2 = N3.frac (174908250095178355883496416806680163795093132680434879146625159410102947499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d52588c6828a67e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH3 = N3.frac (144680006935332790261521948895231770846920374239055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f236ea0a0d030ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-92984824367494760281 : Int) * (144680006935332790261521948895231770846920374239055 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-1921863576338549050007153373753854365554622050279541482770903573282065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH3) = N3.frac (-1921863576338549050007153373753854365554622050279541482770903573282065) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-1921863576338549050007153373753854365554622050279541482770903573282065 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174908250095178355883496416806680163795093132680434879146625159410102947499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH3)) = N3.frac (174908250095178355883496416806680163795093132680434879146625159410102947499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174908250095178355883496416806680163795093132680434879146625159410102947499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174908250095178355883496416806680163795093132680434879146625159410102947499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH3)) = q11EdgeS000G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 2 3 q11EdgeS000G024082F02AtanH3 q11EdgeS000G024082F02AtanH2 q11EdgeS000G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea4a8fad031f0d3c : q11EdgeS000G024082F02AtanH1 = N3.frac (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanH1_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 1 5 = q11EdgeS000G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH1 = N3.frac (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea4a8fad031f0d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH2 = N3.frac (174908250095178355883496416806680163795093132680434879146625159410102947499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d52588c6828a67e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-92984824367494760281 : Int) * (174908250095178355883496416806680163795093132680434879146625159410102947499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-16263812915526008110333044150745018713271293319214451479375953532540585202654949236676533487219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH2) = N3.frac (-16263812915526008110333044150745018713271293319214451479375953532540585202654949236676533487219) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-16263812915526008110333044150745018713271293319214451479375953532540585202654949236676533487219 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH2)) = N3.frac (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH2)) = q11EdgeS000G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 1 4 q11EdgeS000G024082F02AtanH2 q11EdgeS000G024082F02AtanH1 q11EdgeS000G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24ed3d9aa10444aa : q11EdgeS000G024082F02AtanH0 = N3.frac (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanH0_exact : hsum (-q11EdgeS000G024082F02AtanDown ^ 2) 0 6 = q11EdgeS000G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge8 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (-92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F02AtanH0 = N3.frac (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24ed3d9aa10444aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F02AtanH1 = N3.frac (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea4a8fad031f0d3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-92984824367494760281 : Int) * (352421597114034637587068248473825353890732974895528492589782489337133714168603035804552067811047821 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-32769860310960509055206646321117277376742513432792040547060463372382655865315252490185918283889069020072379381822397701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH1) = N3.frac (-32769860310960509055206646321117277376742513432792040547060463372382655865315252490185918283889069020072379381822397701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-32769860310960509055206646321117277376742513432792040547060463372382655865315252490185918283889069020072379381822397701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH1)) = N3.frac (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F02AtanDown ^ 2)) * q11EdgeS000G024082F02AtanH1)) = q11EdgeS000G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F02AtanDown ^ 2) 0 5 q11EdgeS000G024082F02AtanH1 q11EdgeS000G024082F02AtanH0 q11EdgeS000G024082F02AtanH1_exact hBridge33
theorem q11EdgeS000G024082F02AtanP0_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9fbd54bbb830afd : q11EdgeS000G024082F02AtanP1 = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP1_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP1 = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9fbd54bbb830afd
  have hBridge2 : q11EdgeS000G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP0 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92984824367494760281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (92984824367494760281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP0 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 0 q11EdgeS000G024082F02AtanP0 q11EdgeS000G024082F02AtanP1 q11EdgeS000G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6b7a1db42bdaf9e : q11EdgeS000G024082F02AtanP2 = N3.frac (8646177562653847346354349921989655198961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP2_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP2 = N3.frac (8646177562653847346354349921989655198961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6b7a1db42bdaf9e
  have hBridge2 : q11EdgeS000G024082F02AtanP1 = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9fbd54bbb830afd
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92984824367494760281 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8646177562653847346354349921989655198961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP1 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (8646177562653847346354349921989655198961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8646177562653847346354349921989655198961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8646177562653847346354349921989655198961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP1 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 1 q11EdgeS000G024082F02AtanP1 q11EdgeS000G024082F02AtanP2 q11EdgeS000G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cbb66857ddffd85 : q11EdgeS000G024082F02AtanP3 = N3.frac (803963302113541919158062757861481622359252955768018055268041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP3_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP3 = N3.frac (803963302113541919158062757861481622359252955768018055268041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cbb66857ddffd85
  have hBridge2 : q11EdgeS000G024082F02AtanP2 = N3.frac (8646177562653847346354349921989655198961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6b7a1db42bdaf9e
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8646177562653847346354349921989655198961 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (803963302113541919158062757861481622359252955768018055268041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP2 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (803963302113541919158062757861481622359252955768018055268041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (803963302113541919158062757861481622359252955768018055268041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (803963302113541919158062757861481622359252955768018055268041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP2 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 2 q11EdgeS000G024082F02AtanP2 q11EdgeS000G024082F02AtanP3 q11EdgeS000G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c43fa2bab1a4854 : q11EdgeS000G024082F02AtanP4 = N3.frac (74756386444938824354471961945541439582968537875969578340129556676992536495479521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP4_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP4 = N3.frac (74756386444938824354471961945541439582968537875969578340129556676992536495479521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c43fa2bab1a4854
  have hBridge2 : q11EdgeS000G024082F02AtanP3 = N3.frac (803963302113541919158062757861481622359252955768018055268041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cbb66857ddffd85
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (803963302113541919158062757861481622359252955768018055268041 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74756386444938824354471961945541439582968537875969578340129556676992536495479521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP3 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (74756386444938824354471961945541439582968537875969578340129556676992536495479521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74756386444938824354471961945541439582968537875969578340129556676992536495479521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74756386444938824354471961945541439582968537875969578340129556676992536495479521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP3 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 3 q11EdgeS000G024082F02AtanP3 q11EdgeS000G024082F02AtanP4 q11EdgeS000G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da528716424ac8f5 : q11EdgeS000G024082F02AtanP5 = N3.frac (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP5_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP5 = N3.frac (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da528716424ac8f5
  have hBridge2 : q11EdgeS000G024082F02AtanP4 = N3.frac (74756386444938824354471961945541439582968537875969578340129556676992536495479521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c43fa2bab1a4854
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74756386444938824354471961945541439582968537875969578340129556676992536495479521 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP4 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP4 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 4 q11EdgeS000G024082F02AtanP4 q11EdgeS000G024082F02AtanP5 q11EdgeS000G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f295e5ba7bcd73df : q11EdgeS000G024082F02AtanP6 = N3.frac (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanP6_exact : (q11EdgeS000G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G024082F02AtanP6 = N3.frac (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f295e5ba7bcd73df
  have hBridge2 : q11EdgeS000G024082F02AtanP5 = N3.frac (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da528716424ac8f5
  have hBridge3 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9642863909 : Int) * (9642863909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (92984824367494760281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F02AtanDown ^ 2) = (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanDown) := pow_two q11EdgeS000G024082F02AtanDown
  have hBridge10 : (q11EdgeS000G024082F02AtanDown ^ 2) = N3.frac (92984824367494760281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6951209463931202589424080056297506569841468608229032508405668067362737168839915203221694410039705401 : Int) * (92984824367494760281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F02AtanP5 * (q11EdgeS000G024082F02AtanDown ^ 2)) = N3.frac (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F02AtanP5 * (q11EdgeS000G024082F02AtanDown ^ 2)) = q11EdgeS000G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F02AtanDown ^ 2) 5 q11EdgeS000G024082F02AtanP5 q11EdgeS000G024082F02AtanP6 q11EdgeS000G024082F02AtanP5_exact hBridge19
def q11EdgeS000G024082F02AtanSeries : QI := ⟨((193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Rat) / (6435 * 2 ^ 520)), ((193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G024082F02AtanShifted : QI := ⟨((193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Rat) / (6435 * 2 ^ 520)), ((193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G024082F02AtanPositive : QI := ⟨((658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Rat) / (122737884521484375 * 2 ^ 520)), ((658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G024082F02AtanValue : QI := ⟨((1717466209485 : Rat) / 1099511627776), ((1717466209487 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6592d639e0fd9bde : q11EdgeS000G024082F02AtanSeries.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98276548c5ded293 : q11EdgeS000G024082F02AtanSeries.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanSeries_exact : atser q11EdgeS000G024082F02AtanRatio = q11EdgeS000G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082F02AtanRatio q11EdgeS000G024082F02AtanDown q11EdgeS000G024082F02AtanUp q11EdgeS000G024082F02AtanH0 q11EdgeS000G024082F02AtanP6 q11EdgeS000G024082F02AtanSeries
    q11EdgeS000G024082F02AtanDown_exact q11EdgeS000G024082F02AtanUp_exact q11EdgeS000G024082F02AtanH0_exact q11EdgeS000G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02AtanDown = N3.frac (9642863909) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082F02AtanUp = N3.frac (4821431955) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082F02AtanH0 = N3.frac (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24ed3d9aa10444aa
  have hBridge7 : q11EdgeS000G024082F02AtanP6 = N3.frac (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f295e5ba7bcd73df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9642863909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9642863909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9642863909 : Int) * (1278180919792708791370624783495169760515827624937032846810629321024248190242471076089184263955384337491751997747128186823419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (12325324660641535365654808367546511359506247427770502436057743237281897787547690298596787804146105214223090924254431701116156431084871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) = N3.frac (12325324660641535365654808367546511359506247427770502436057743237281897787547690298596787804146105214223090924254431701116156431084871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9642863909 : Int) * (646356991145310276496358156873182506173557827739614629838494571467241363719963455081326748171649825840013680032355977681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) = N3.frac (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat)) = N3.frac (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((12325324660641535365654808367546511359506247427770502436057743237281897787547690298596787804146105214223090924254431701116156431084871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) - ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat))) = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((12325324660641535365654808367546511359506247427770502436057743237281897787547690298596787804146105214223090924254431701116156431084871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6232732502244945039833543040850171878751170467234768963638013802093882922007177583802668359780733842578803523250279409420524415029 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (193705241825972101309467364459203635355589069895708151673370511495426337614882802944447418982224342624922807776129912093319460159761439188663350579716055662203 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) + ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat))) = N3.frac (193705241825972101309467364459203635355589069895708151673370511495426337614882802944447418982224342624922807776129912093319460159761439188663350579716055662203) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4821431955 : Int) * 1099511627776 - (9642863909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082F02AtanUp - q11EdgeS000G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((193705241825972101309467364459203635355589069895708151673370511495426337614882802944447418982224342624922807776129912093319460159761439188663350579716055662203 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) + ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F02AtanUp - q11EdgeS000G024082F02AtanDown)) = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082F02AtanSeries.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6592d639e0fd9bde
  have hBridge52 : q11EdgeS000G024082F02AtanSeries.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98276548c5ded293
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) - ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat))) = q11EdgeS000G024082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanH0) + ((q11EdgeS000G024082F02AtanDown * q11EdgeS000G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F02AtanUp - q11EdgeS000G024082F02AtanDown)) = q11EdgeS000G024082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8dd1bf220dd6dad : q11EdgeS000G024082F02AtanShifted.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bc246a1e78f667b : q11EdgeS000G024082F02AtanShifted.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanShifted_exact : atanS q11EdgeS000G024082F02AtanReduced = q11EdgeS000G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082F02AtanReduced q11EdgeS000G024082F02AtanRatio q11EdgeS000G024082F02AtanIndex q11EdgeS000G024082F02AtanSeries q11EdgeS000G024082F02AtanShifted
    q11EdgeS000G024082F02AtanIndex_exact q11EdgeS000G024082F02AtanRatio_exact q11EdgeS000G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02AtanSeries.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6592d639e0fd9bde
  have hBridge5 : q11EdgeS000G024082F02AtanSeries.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98276548c5ded293
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082F02AtanSeries.lo) = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082F02AtanSeries.hi) = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082F02AtanShifted.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8dd1bf220dd6dad
  have hBridge17 : q11EdgeS000G024082F02AtanShifted.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bc246a1e78f667b
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082F02AtanSeries.lo) = q11EdgeS000G024082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082F02AtanSeries.hi) = q11EdgeS000G024082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6b1540ca873a4573 : q11EdgeS000G024082F02AtanPositive.lo = N3.frac (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95413bf95b21d036 : q11EdgeS000G024082F02AtanPositive.hi = N3.frac (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F02AtanPositive_exact : atanP q11EdgeS000G024082F02AtanMagnitude = q11EdgeS000G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082F02AtanMagnitude q11EdgeS000G024082F02AtanReduced q11EdgeS000G024082F02AtanShifted q11EdgeS000G024082F02AtanPositive
    q11EdgeS000G024082F02AtanReduced_exact q11EdgeS000G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02AtanMagnitude = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (24536149685443779216221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24320964373793779216220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082F02AtanShifted.lo = N3.frac (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8dd1bf220dd6dad
  have hBridge24 : q11EdgeS000G024082F02AtanShifted.hi = N3.frac (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bc246a1e78f667b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (193705241846060553230750774468144213529308095073200380721419600851205012650072070083752610747698512398136378610543398395085711778093646912159570695662032944763 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F02AtanShifted.hi) = N3.frac (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (193705241825972101309467358288798458133093480460500541231700351531767575052461528942813754909280249837816999811488235910392956006745951170886735253396884783493 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F02AtanShifted.lo) = N3.frac (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082F02AtanPositive.lo = N3.frac (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b1540ca873a4573
  have hBridge46 : q11EdgeS000G024082F02AtanPositive.hi = N3.frac (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95413bf95b21d036
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F02AtanShifted.hi) = q11EdgeS000G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F02AtanShifted.lo) = q11EdgeS000G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082F02AtanValue_exact : atanI q11EdgeS000G024082F02AtanArgument = q11EdgeS000G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082F02AtanArgument q11EdgeS000G024082F02AtanMagnitude q11EdgeS000G024082F02AtanPositive q11EdgeS000G024082F02AtanValue
    q11EdgeS000G024082F02AtanMagnitude_exact q11EdgeS000G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02AtanArgument = N3.frac (24536149685443779216221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (24536149685443779216221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536149685443779216221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F02AtanPositive.lo = N3.frac (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b1540ca873a4573
  have hBridge10 : q11EdgeS000G024082F02AtanPositive.hi = N3.frac (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95413bf95b21d036
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1717466209485 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64502177542534187706834440037019056501213058820619784825705704322491381931784306486871407748648569045206456084902404010319202898446852838284633099311309668587535535676850176 rfl
  have hInt13 : (658058879388262929687004362101006837651463134649828326521158096323755065269778858485278940546634350389584082861495547361312335193776770696233682504906919223481988721385812401 : Int) * 1099511627776 < ((1717466209485 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356783193693699270963863073944692954389068772505122653580793894751481037665497308726605453133695295980112660162314577128567058019008597247678748401441381531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G024082F02AtanPositive.lo) = N3.frac (1717466209485) 1099511627776 := root129_rdn_cert (1717466209485 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1717466209487 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64502179858575138540447520132994984010201626296434454408601399295829346863098711795581864155535908098131674249448529179503126982437112051862117045497232483696921888300204031 rfl
  have hInt17 : (658058879388646086502184584584388050633373572113930532806111047558772705638645663982268882750181409530721035395564538309758418456808885565255003523587693715146966456526294607 : Int) * 1099511627776 ≤ (1717466209487 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356783191377658320130249993848717026880080205029307983997898199778143072734182903417894996726807956927187441997768451959383133935018338034101264455255458716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G024082F02AtanPositive.hi) = N3.frac (1717466209487) 1099511627776 := root129_rup_cert (1717466209487 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082F02AtanValue.lo = N3.frac (1717466209485) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082F02AtanValue.hi = N3.frac (1717466209487) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717466209485 : Int) * 1099511627776 = (1717466209485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082F02AtanPositive.lo) = q11EdgeS000G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717466209487 : Int) * 1099511627776 = (1717466209487 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082F02AtanPositive.hi) = q11EdgeS000G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082F02 : EV := ⟨⟨((3258273071241 : Rat) / 1099511627776), ((3258273071347 : Rat) / 1099511627776)⟩, ⟨((3497315455757 : Rat) / 2199023255552), ((437164431975 : Rat) / 274877906944)⟩, ⟨((1717466209485 : Rat) / 1099511627776), ((1717466209487 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082F02AtU_exact : edge q11EdgeS000G024082F02U q11EdgeS000G024082Y = q11EdgeS000G024082F02 := by
  refine q11Edge082_exact q11EdgeS000G024082F02U q11EdgeS000G024082Y q11EdgeS000G024082F02LogArgument q11EdgeS000G024082F02AtanArgument q11EdgeS000G024082F02LogValue q11EdgeS000G024082F02AtanValue q11EdgeS000G024082F02
    q11EdgeS000G024082F02LogArgument_exact q11EdgeS000G024082F02AtanArgument_exact q11EdgeS000G024082F02LogValue_exact q11EdgeS000G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F02U = N3.frac (24536149685443779216221) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (24536149685443779216221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536149685443779216221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082F02LogValue.lo = N3.frac (3497315455757) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082F02LogValue.hi = N3.frac (437164431975) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497315455757 : Int) * (2199023255552 : Int) = (3497315455757 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) = N3.frac (3497315455757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (437164431975 : Int) * (274877906944 : Int) = (437164431975 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) = N3.frac (437164431975) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082F02AtanValue.lo = N3.frac (1717466209485) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082F02AtanValue.hi = N3.frac (1717466209487) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497315455757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298292200205 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298292200205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24536149685443779216221 : Int) * (1298292200205 : Int) * (2199799939082010734353614635008000 : Int) = (6371018351934804556091562503105061 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (6371018351934804556091562503105061) (2199799939082010734353614635008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1717466209485 : Int) * (8592968512039104431068807168 : Int) = (577458596150584235937890625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.lo) = N3.frac (577458596150584235937890625) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6371018351934804556091562503105061 : Int) * 8592968512039104431068807168 + (577458596150584235937890625 : Int) * 2199799939082010734353614635008000) * (2199799939082010734353614635008000 : Int) = (6518847752549354120491662503105061 : Int) * 2199799939082010734353614635008000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.lo)) = N3.frac (6518847752549354120491662503105061) (2199799939082010734353614635008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((437164431975 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162286525031 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (162286525031) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24536149685443779216221 : Int) * (162286525031 : Int) * (1374874961926256708971009146880000 : Int) = (3981886470091134652116486877727851 : Int) * 5001765973888747645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (3981886470091134652116486877727851) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1717466209487 : Int) * (8592968512039104431068807168 : Int) = (577458596151256690036796875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.hi) = N3.frac (577458596151256690036796875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3981886470091134652116486877727851 : Int) * 8592968512039104431068807168 + (577458596151256690036796875 : Int) * 1374874961926256708971009146880000) * (1374874961926256708971009146880000 : Int) = (4074279845475335722522374377727851 : Int) * 1374874961926256708971009146880000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.hi)) = N3.frac (4074279845475335722522374377727851) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199799939082010734353614635008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3258273071241 : Int) * 2199799939082010734353614635008000 ≤ (6518847752549354120491662503105061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951781203158932488186877848846336 rfl
  have hInt80 : (6518847752549354120491662503105061 : Int) * 1099511627776 < ((3258273071241 : Int)+1) * 2199799939082010734353614635008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248018735923078246166736786161663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.lo))) = N3.frac (3258273071241) 1099511627776 := root129_rdn_cert (3258273071241 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374874961926256708971009146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3258273071347 : Int)-1) * 1374874961926256708971009146880000 < (4074279845475335722522374377727851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1356869230848872358267700039909375 rfl
  have hInt84 : (4074279845475335722522374377727851 : Int) * 1099511627776 ≤ (3258273071347 : Int) * 1374874961926256708971009146880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18005731077384350703309106970624 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.hi))) = N3.frac (3258273071347) 1099511627776 := root129_rup_cert (3258273071347 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082F02.g.lo = N3.frac (3258273071241) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3258273071241 : Int) * 1099511627776 = (3258273071241 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.lo))) = q11EdgeS000G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082F02.g.hi = N3.frac (3258273071347) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3258273071347 : Int) * 1099511627776 = (3258273071347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F02AtanValue.hi))) = q11EdgeS000G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082F02.l.lo = N3.frac (3497315455757) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497315455757 : Int) * 2199023255552 = (3497315455757 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.lo) = q11EdgeS000G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082F02.l.hi = N3.frac (437164431975) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (437164431975 : Int) * 274877906944 = (437164431975 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F02LogValue.hi) = q11EdgeS000G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082F02.a.lo = N3.frac (1717466209485) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717466209485 : Int) * 1099511627776 = (1717466209485 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082F02AtanValue.lo = q11EdgeS000G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082F02.a.hi = N3.frac (1717466209487) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717466209487 : Int) * 1099511627776 = (1717466209487 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082F02AtanValue.hi = q11EdgeS000G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082F02_exact : edge (q11EdgeS000G024082X + frequencyEdge 2) q11EdgeS000G024082Y = q11EdgeS000G024082F02 := by
  rw [q11EdgeS000G024082F02U_exact]
  exact q11EdgeS000G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
