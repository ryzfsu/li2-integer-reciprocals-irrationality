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
def q11EdgeS000G024082F04U : Rat := ((34539681633221274506221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082F04LogArgument : Rat := ((1193035912042632956311516698284889347367700841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082F04AtanArgument : Rat := ((34539681633221274506221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082F04U_exact : q11EdgeS000G024082X + frequencyEdge 4 = q11EdgeS000G024082F04U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 2 + (9 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (34539681633221274506221 : Int) * 5001765973888747645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G024082X + frequencyEdge 4) = N3.frac (34539681633221274506221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082F04U = N3.frac (34539681633221274506221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34539681633221274506221 : Int) * 5001765973888747645000 = (34539681633221274506221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X + frequencyEdge 4) = q11EdgeS000G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082F04LogArgument_exact : q11EdgeS000G024082F04U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082F04LogArgument := by
  have hBridge1 : q11EdgeS000G024082F04U = N3.frac (34539681633221274506221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34539681633221274506221 : Int) * (34539681633221274506221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (1192989607324283048685794198284889347367700841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082F04U * q11EdgeS000G024082F04U) = N3.frac (1192989607324283048685794198284889347367700841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04U ^ 2) = (q11EdgeS000G024082F04U * q11EdgeS000G024082F04U) := pow_two q11EdgeS000G024082F04U
  have hBridge8 : (q11EdgeS000G024082F04U ^ 2) = N3.frac (1192989607324283048685794198284889347367700841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192989607324283048685794198284889347367700841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082F04U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082F04LogArgument = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 = (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082F04U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082F04AtanArgument_exact : q11EdgeS000G024082F04U / q11EdgeS000G024082Y = q11EdgeS000G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G024082F04U = N3.frac (34539681633221274506221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34539681633221274506221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (34539681633221274506221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082F04U / q11EdgeS000G024082Y) = N3.frac (34539681633221274506221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082F04AtanArgument = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34539681633221274506221 : Int) * 215185311650000000000 = (34539681633221274506221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082F04U / q11EdgeS000G024082Y) = q11EdgeS000G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082F04LogK : Int := 6
def q11EdgeS000G024082F04LogDown : Rat := ((819269210613 : Rat) / 1099511627776)
def q11EdgeS000G024082F04LogUp : Rat := ((409634605307 : Rat) / 549755813888)
def q11EdgeS000G024082F04LogY : Rat := ((-280242417163 : Rat) / 1918780838389)
theorem q11EdgeS000G024082F04LogK_exact : logRed q11EdgeS000G024082F04LogArgument = q11EdgeS000G024082F04LogK := by
  have hBridge1 : q11EdgeS000G024082F04LogArgument = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12496868088868537578437610433312387303739239 : Int) * 1193035912042632956311516698284889347367700841 + (595947451325558243072258865624262354372076145 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082F04LogArgument.num = (1193035912042632956311516698284889347367700841 : Int) ∧ q11EdgeS000G024082F04LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-12496868088868537578437610433312387303739239) (595947451325558243072258865624262354372076145) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193035912042632956311516698284889347367700841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193035912042632956311516698284889347367700841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193035912042632956311516698284889347367700841 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1193035912042632956311516698284889347367700841 : Int) * 1 * (800565211441640070031348465487777472800000000 : Int) = (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193035912042632956311516698284889347367700841) (800565211441640070031348465487777472800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800565211441640070031348465487777472800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800565211441640070031348465487777472799999999 rfl
  have hInt41 : (4 : Int) * 800565211441640070031348465487777472800000000 < (1193035912042632956311516698284889347367700841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376846890361338588809156232903558150903102522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193035912042632956311516698284889347367700841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G024082F04LogDown_exact : rdn (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK) = q11EdgeS000G024082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogArgument = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601130422883280140062696930975554945600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193035912042632956311516698284889347367700841 : Int) * 1 * (1601130422883280140062696930975554945600000000 : Int) = (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK) = N3.frac (1193035912042632956311516698284889347367700841) (1601130422883280140062696930975554945600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601130422883280140062696930975554945600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819269210613 : Int) * 1601130422883280140062696930975554945600000000 ≤ (1193035912042632956311516698284889347367700841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176331117673026898423105426982894841714159616 rfl
  have hInt18 : (1193035912042632956311516698284889347367700841 : Int) * 1099511627776 < ((819269210613 : Int)+1) * 1601130422883280140062696930975554945600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424799305210253241639591503992660103885840383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK)) = N3.frac (819269210613) 1099511627776 := root129_rdn_cert (819269210613 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F04LogDown = N3.frac (819269210613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819269210613 : Int) * 1099511627776 = (819269210613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK)) = q11EdgeS000G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F04LogUp_exact : rup (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK) = q11EdgeS000G024082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogArgument = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601130422883280140062696930975554945600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193035912042632956311516698284889347367700841 : Int) * 1 * (1601130422883280140062696930975554945600000000 : Int) = (1193035912042632956311516698284889347367700841 : Int) * 25017662857551252188479639546493046025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK) = N3.frac (1193035912042632956311516698284889347367700841) (1601130422883280140062696930975554945600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601130422883280140062696930975554945600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819269210614 : Int)-1) * 1601130422883280140062696930975554945600000000 < (1193035912042632956311516698284889347367700841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176331117673026898423105426982894841714159615 rfl
  have hInt18 : (1193035912042632956311516698284889347367700841 : Int) * 1099511627776 ≤ (819269210614 : Int) * 1601130422883280140062696930975554945600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424799305210253241639591503992660103885840384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK)) = N3.frac (819269210614) 1099511627776 := root129_rup_cert (819269210614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F04LogUp = N3.frac (409634605307) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819269210614 : Int) * 549755813888 = (409634605307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082F04LogArgument / pow2z q11EdgeS000G024082F04LogK)) = q11EdgeS000G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F04LogY_exact : logCoordinate q11EdgeS000G024082F04LogDown = q11EdgeS000G024082F04LogY := by
  have hBridge1 : q11EdgeS000G024082F04LogDown = N3.frac (819269210613) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819269210613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280242417163 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082F04LogDown - (1 : Rat)) = N3.frac (-280242417163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819269210613 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918780838389 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082F04LogDown + (1 : Rat)) = N3.frac (1918780838389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280242417163 : Int) * 1099511627776 * (1918780838389 : Int) = (-280242417163 : Int) * 1099511627776 * (1918780838389 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082F04LogDown - (1 : Rat)) / (q11EdgeS000G024082F04LogDown + (1 : Rat))) = N3.frac (-280242417163) (1918780838389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082F04LogDown = ((q11EdgeS000G024082F04LogDown - (1 : Rat)) / (q11EdgeS000G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082F04LogDown = N3.frac (-280242417163) (1918780838389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt23 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280242417163 : Int) * 1918780838389 = (-280242417163 : Int) * 1918780838389 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082F04LogDown = q11EdgeS000G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082F04LogH0 : Rat := ((2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188 : Rat) / 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465)
def q11EdgeS000G024082F04LogH1 : Rat := ((214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467 : Rat) / 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665)
def q11EdgeS000G024082F04LogH2 : Rat := ((35120667561810454095316960685792413237217480396092763046457537648845100068448 : Rat) / 172924080776006076496342785697544804158193237798634806066191330387355791322865)
def q11EdgeS000G024082F04LogH3 : Rat := ((1364603969548306878930371497183862405337603677174975 : Rat) / 9393657594922183571452394615236280527864164976597413)
def q11EdgeS000G024082F04LogH4 : Rat := ((41205741274852979349985652 : Rat) / 364490270671110579875416779)
def q11EdgeS000G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F04LogP1 : Rat := ((78535812377360916968569 : Rat) / 3681719905768793736115321)
def q11EdgeS000G024082F04LogP2 : Rat := ((6167873825772036204783551441415227036533907761 : Rat) / 13555061464534175427781233211019163820871810933041)
def q11EdgeS000G024082F04LogP3 : Rat := ((484398981548067912875845869671795172975114158457742865299079582164009 : Rat) / 49905939617894971571816099768411198891253459682145687176389994339785221161)
def q11EdgeS000G024082F04LogP4 : Rat := ((38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121 : Rat) / 183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681)
def q11EdgeS000G024082F04LogP5 : Rat := ((2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849 : Rat) / 676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601)
def q11EdgeS000G024082F04LogP6 : Rat := ((234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081 : Rat) / 2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921)
theorem q11EdgeS000G024082F04LogH6_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 6 0 = q11EdgeS000G024082F04LogH6 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082F04LogH5_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 5 1 = q11EdgeS000G024082F04LogH5 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681719905768793736115321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH6)) = q11EdgeS000G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 5 0 q11EdgeS000G024082F04LogH6 q11EdgeS000G024082F04LogH5 q11EdgeS000G024082F04LogH6_exact hBridge32
theorem q11EdgeS000G024082F04LogH4_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 4 2 = q11EdgeS000G024082F04LogH4 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH4 = N3.frac (41205741274852979349985652) (364490270671110579875416779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40498918963456731097268531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (1 : Int) * (40498918963456731097268531 : Int) = (78535812377360916968569 : Int) * 3681719905768793736115321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH5) = N3.frac (78535812377360916968569) (40498918963456731097268531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40498918963456731097268531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364490270671110579875416779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40498918963456731097268531 + (78535812377360916968569 : Int) * 9) * (364490270671110579875416779 : Int) = (41205741274852979349985652 : Int) * 9 * 40498918963456731097268531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH5)) = N3.frac (41205741274852979349985652) (364490270671110579875416779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364490270671110579875416779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364490270671110579875416779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41205741274852979349985652 : Int) * 364490270671110579875416779 = (41205741274852979349985652 : Int) * 364490270671110579875416779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH5)) = q11EdgeS000G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 4 1 q11EdgeS000G024082F04LogH5 q11EdgeS000G024082F04LogH4 q11EdgeS000G024082F04LogH5_exact hBridge32
theorem q11EdgeS000G024082F04LogH3_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 3 3 = q11EdgeS000G024082F04LogH3 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH3 = N3.frac (1364603969548306878930371497183862405337603677174975) (9393657594922183571452394615236280527864164976597413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH4 = N3.frac (41205741274852979349985652) (364490270671110579875416779) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364490270671110579875416779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341951084988883367350342087890897218266309282371059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (41205741274852979349985652 : Int) * (1341951084988883367350342087890897218266309282371059 : Int) = (3236126365631930225718487041852169581613484971988 : Int) * 3681719905768793736115321 * 364490270671110579875416779 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH4) = N3.frac (3236126365631930225718487041852169581613484971988) (1341951084988883367350342087890897218266309282371059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341951084988883367350342087890897218266309282371059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9393657594922183571452394615236280527864164976597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341951084988883367350342087890897218266309282371059 + (3236126365631930225718487041852169581613484971988 : Int) * 7) * (9393657594922183571452394615236280527864164976597413 : Int) = (1364603969548306878930371497183862405337603677174975 : Int) * 7 * 1341951084988883367350342087890897218266309282371059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH4)) = N3.frac (1364603969548306878930371497183862405337603677174975) (9393657594922183571452394615236280527864164976597413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9393657594922183571452394615236280527864164976597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9393657594922183571452394615236280527864164976597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364603969548306878930371497183862405337603677174975 : Int) * 9393657594922183571452394615236280527864164976597413 = (1364603969548306878930371497183862405337603677174975 : Int) * 9393657594922183571452394615236280527864164976597413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH4)) = q11EdgeS000G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 3 2 q11EdgeS000G024082F04LogH4 q11EdgeS000G024082F04LogH3 q11EdgeS000G024082F04LogH4_exact hBridge32
theorem q11EdgeS000G024082F04LogH2_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 2 4 = q11EdgeS000G024082F04LogH2 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH2 = N3.frac (35120667561810454095316960685792413237217480396092763046457537648845100068448) (172924080776006076496342785697544804158193237798634806066191330387355791322865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH3 = N3.frac (1364603969548306878930371497183862405337603677174975) (9393657594922183571452394615236280527864164976597413) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9393657594922183571452394615236280527864164976597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34584816155201215299268557139508960831638647559726961213238266077471158264573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (1364603969548306878930371497183862405337603677174975 : Int) * (34584816155201215299268557139508960831638647559726961213238266077471158264573 : Int) = (107170281321847759209680709256690481115766567273160366643854314274788360775 : Int) * 3681719905768793736115321 * 9393657594922183571452394615236280527864164976597413 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH3) = N3.frac (107170281321847759209680709256690481115766567273160366643854314274788360775) (34584816155201215299268557139508960831638647559726961213238266077471158264573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34584816155201215299268557139508960831638647559726961213238266077471158264573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172924080776006076496342785697544804158193237798634806066191330387355791322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34584816155201215299268557139508960831638647559726961213238266077471158264573 + (107170281321847759209680709256690481115766567273160366643854314274788360775 : Int) * 5) * (172924080776006076496342785697544804158193237798634806066191330387355791322865 : Int) = (35120667561810454095316960685792413237217480396092763046457537648845100068448 : Int) * 5 * 34584816155201215299268557139508960831638647559726961213238266077471158264573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH3)) = N3.frac (35120667561810454095316960685792413237217480396092763046457537648845100068448) (172924080776006076496342785697544804158193237798634806066191330387355791322865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172924080776006076496342785697544804158193237798634806066191330387355791322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172924080776006076496342785697544804158193237798634806066191330387355791322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35120667561810454095316960685792413237217480396092763046457537648845100068448 : Int) * 172924080776006076496342785697544804158193237798634806066191330387355791322865 = (35120667561810454095316960685792413237217480396092763046457537648845100068448 : Int) * 172924080776006076496342785697544804158193237798634806066191330387355791322865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH3)) = q11EdgeS000G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 2 3 q11EdgeS000G024082F04LogH3 q11EdgeS000G024082F04LogH2 q11EdgeS000G024082F04LogH3_exact hBridge32
theorem q11EdgeS000G024082F04LogH1_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 1 5 = q11EdgeS000G024082F04LogH1 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH1 = N3.frac (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467) (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH2 = N3.frac (35120667561810454095316960685792413237217480396092763046457537648845100068448) (172924080776006076496342785697544804158193237798634806066191330387355791322865) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172924080776006076496342785697544804158193237798634806066191330387355791322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (35120667561810454095316960685792413237217480396092763046457537648845100068448 : Int) * (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) = (2758230158202011518137512340290733344398089983025412363417242096717959169513823346721449706564610912 : Int) * 3681719905768793736115321 * 172924080776006076496342785697544804158193237798634806066191330387355791322865 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH2) = N3.frac (2758230158202011518137512340290733344398089983025412363417242096717959169513823346721449706564610912) (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 + (2758230158202011518137512340290733344398089983025412363417242096717959169513823346721449706564610912 : Int) * 3) * (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) = (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467 : Int) * 3 * 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH2)) = N3.frac (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467) (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467 : Int) * 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 = (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467 : Int) * 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH2)) = q11EdgeS000G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 1 4 q11EdgeS000G024082F04LogH2 q11EdgeS000G024082F04LogH1 q11EdgeS000G024082F04LogH2_exact hBridge32
theorem q11EdgeS000G024082F04LogH0_exact : hsum (q11EdgeS000G024082F04LogY ^ 2) 0 6 = q11EdgeS000G024082F04LogH0 := by
  have hBridge1 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt2 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge6 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge8 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F04LogH0 = N3.frac (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188) (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F04LogH1 = N3.frac (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467) (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665) := rfl
  have hInt19 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78535812377360916968569 : Int) * (214977573618132800972014566484722390810812888264766887689146321849050705129541552850643790634825982467 : Int) * (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) = (16883438387013971756388194740892034635589446607558154080816221611790917469698462666009116280660338338408968099729826784079723 : Int) * 3681719905768793736115321 * 636658030379792368361631162433294972399244394845224425977187239256998237880083188511767022784784114665 := rfl
  have hBridge23 : ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH1) = N3.frac (16883438387013971756388194740892034635589446607558154080816221611790917469698462666009116280660338338408968099729826784079723) (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 + (16883438387013971756388194740892034635589446607558154080816221611790917469698462666009116280660338338408968099729826784079723 : Int) * 1) * (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) = (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188 : Int) * 1 * 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH1)) = N3.frac (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188) (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188 : Int) * 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 = (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188 : Int) * 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F04LogY ^ 2) * q11EdgeS000G024082F04LogH1)) = q11EdgeS000G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 0 5 q11EdgeS000G024082F04LogH1 q11EdgeS000G024082F04LogH0 q11EdgeS000G024082F04LogH1_exact hBridge32
theorem q11EdgeS000G024082F04LogP0_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F04LogP0 := by
  have hBridge1 : q11EdgeS000G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082F04LogP1_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F04LogP1 := by
  have hBridge1 : q11EdgeS000G024082F04LogP1 = N3.frac (78535812377360916968569) (3681719905768793736115321) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78535812377360916968569 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP0 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78535812377360916968569 : Int) * 3681719905768793736115321 = (78535812377360916968569 : Int) * 3681719905768793736115321 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP0 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 0 q11EdgeS000G024082F04LogP0 q11EdgeS000G024082F04LogP1 q11EdgeS000G024082F04LogP0_exact hBridge19
theorem q11EdgeS000G024082F04LogP2_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F04LogP2 := by
  have hBridge1 : q11EdgeS000G024082F04LogP2 = N3.frac (6167873825772036204783551441415227036533907761) (13555061464534175427781233211019163820871810933041) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP1 = N3.frac (78535812377360916968569) (3681719905768793736115321) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13555061464534175427781233211019163820871810933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78535812377360916968569 : Int) * (78535812377360916968569 : Int) * (13555061464534175427781233211019163820871810933041 : Int) = (6167873825772036204783551441415227036533907761 : Int) * 3681719905768793736115321 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP1 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (6167873825772036204783551441415227036533907761) (13555061464534175427781233211019163820871810933041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13555061464534175427781233211019163820871810933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13555061464534175427781233211019163820871810933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6167873825772036204783551441415227036533907761 : Int) * 13555061464534175427781233211019163820871810933041 = (6167873825772036204783551441415227036533907761 : Int) * 13555061464534175427781233211019163820871810933041 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP1 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 1 q11EdgeS000G024082F04LogP1 q11EdgeS000G024082F04LogP2 q11EdgeS000G024082F04LogP1_exact hBridge19
theorem q11EdgeS000G024082F04LogP3_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F04LogP3 := by
  have hBridge1 : q11EdgeS000G024082F04LogP3 = N3.frac (484398981548067912875845869671795172975114158457742865299079582164009) (49905939617894971571816099768411198891253459682145687176389994339785221161) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP2 = N3.frac (6167873825772036204783551441415227036533907761) (13555061464534175427781233211019163820871810933041) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (13555061464534175427781233211019163820871810933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49905939617894971571816099768411198891253459682145687176389994339785221161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6167873825772036204783551441415227036533907761 : Int) * (78535812377360916968569 : Int) * (49905939617894971571816099768411198891253459682145687176389994339785221161 : Int) = (484398981548067912875845869671795172975114158457742865299079582164009 : Int) * 13555061464534175427781233211019163820871810933041 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP2 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (484398981548067912875845869671795172975114158457742865299079582164009) (49905939617894971571816099768411198891253459682145687176389994339785221161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49905939617894971571816099768411198891253459682145687176389994339785221161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49905939617894971571816099768411198891253459682145687176389994339785221161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484398981548067912875845869671795172975114158457742865299079582164009 : Int) * 49905939617894971571816099768411198891253459682145687176389994339785221161 = (484398981548067912875845869671795172975114158457742865299079582164009 : Int) * 49905939617894971571816099768411198891253459682145687176389994339785221161 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP2 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 2 q11EdgeS000G024082F04LogP2 q11EdgeS000G024082F04LogP3 q11EdgeS000G024082F04LogP2_exact hBridge19
theorem q11EdgeS000G024082F04LogP4_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F04LogP4 := by
  have hBridge1 : q11EdgeS000G024082F04LogP4 = N3.frac (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121) (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP3 = N3.frac (484398981548067912875845869671795172975114158457742865299079582164009) (49905939617894971571816099768411198891253459682145687176389994339785221161) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (49905939617894971571816099768411198891253459682145687176389994339785221161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484398981548067912875845869671795172975114158457742865299079582164009 : Int) * (78535812377360916968569 : Int) * (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 : Int) = (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121 : Int) * 49905939617894971571816099768411198891253459682145687176389994339785221161 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP3 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121) (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121 : Int) * 183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 = (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121 : Int) * 183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP3 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 3 q11EdgeS000G024082F04LogP3 q11EdgeS000G024082F04LogP4 q11EdgeS000G024082F04LogP3_exact hBridge19
theorem q11EdgeS000G024082F04LogP5_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F04LogP5 := by
  have hBridge1 : q11EdgeS000G024082F04LogP5 = N3.frac (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849) (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP4 = N3.frac (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121) (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38042667530643774424469653353588589367691450207584006546986178122853998372479910289256033121 : Int) * (78535812377360916968569 : Int) * (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 : Int) = (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849 : Int) * 183739691307299384808551562029810958845380777733109502446518683768253459705651713856209818985507681 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP4 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849) (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849 : Int) * 676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 = (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849 : Int) * 676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP4 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 4 q11EdgeS000G024082F04LogP4 q11EdgeS000G024082F04LogP5 q11EdgeS000G024082F04LogP4_exact hBridge19
theorem q11EdgeS000G024082F04LogP6_exact : (q11EdgeS000G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F04LogP6 := by
  have hBridge1 : q11EdgeS000G024082F04LogP6 = N3.frac (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081) (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921) := rfl
  have hBridge2 : q11EdgeS000G024082F04LogP5 = N3.frac (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849) (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601) := rfl
  have hBridge3 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hInt4 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge8 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge10 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge9.trans hBridge8
  have hInt11 : (676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2987711799520959610464698129485954134173024257482031383358706745285109372616589126629979925042605098021325579973849 : Int) * (78535812377360916968569 : Int) * (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 : Int) = (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081 : Int) * 676478078965897540596713363202714283045215311793692396743025057935899329703046472514644197052424510499454457467913947280601 * 3681719905768793736115321 := rfl
  have hBridge15 : (q11EdgeS000G024082F04LogP5 * (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081) (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081 : Int) * 2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 = (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081 : Int) * 2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 := rfl
  have hBridge19 : (q11EdgeS000G024082F04LogP5 * (q11EdgeS000G024082F04LogY ^ 2)) = q11EdgeS000G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04LogY ^ 2) 5 q11EdgeS000G024082F04LogP5 q11EdgeS000G024082F04LogP6 q11EdgeS000G024082F04LogP5_exact hBridge19
def q11EdgeS000G024082F04LogPositive : QI := ⟨((2124627238991 : Rat) / 549755813888), ((4249254478047 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082F04LogPositive_exact : logPos q11EdgeS000G024082F04LogArgument q11EdgeS000G024082F04LogK = q11EdgeS000G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082F04LogArgument q11EdgeS000G024082F04LogK q11EdgeS000G024082F04LogDown q11EdgeS000G024082F04LogUp q11EdgeS000G024082F04LogY q11EdgeS000G024082F04LogH0 q11EdgeS000G024082F04LogP6 q11EdgeS000G024082F04LogPositive
    q11EdgeS000G024082F04LogDown_exact q11EdgeS000G024082F04LogUp_exact q11EdgeS000G024082F04LogY_exact q11EdgeS000G024082F04LogH0_exact q11EdgeS000G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04LogDown = N3.frac (819269210613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082F04LogUp = N3.frac (409634605307) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082F04LogY = N3.frac (-280242417163) (1918780838389) := rfl
  have hBridge7 : q11EdgeS000G024082F04LogH0 = N3.frac (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188) (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465) := rfl
  have hBridge8 : q11EdgeS000G024082F04LogP6 = N3.frac (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081) (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819269210613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819269210612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918780838389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918780838388 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280242417163 : Int) * 1 < (0 : Int) * 1918780838389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280242417162 rfl
  have hBridge16 : q11EdgeS000G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082F04LogY) = N3.frac (280242417163) (1918780838389) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280242417163) (1918780838389))
  have hInt18 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280242417163 : Int) * (2360879982003848949923999998238297025387260501972702308795398047359682094890754489929251259067311267219018663226051654111362188 : Int) * (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) = (-661618712788498570096241104651908100071278659219586824859853183602807660343436570678568513699784430444762395107277775020862546347680432644 : Int) * 1918780838389 * 2343996543616834978167611803497404990751671055365144154714581825747891177421056027263242142786650928880609695126321827327282465 := rfl
  have hBridge22 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0) = N3.frac (-661618712788498570096241104651908100071278659219586824859853183602807660343436570678568513699784430444762395107277775020862546347680432644) (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-661618712788498570096241104651908100071278659219586824859853183602807660343436570678568513699784430444762395107277775020862546347680432644 : Int) * (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) = (-1323237425576997140192482209303816200142557318439173649719706367205615320686873141357137027399568860889524790214555550041725092695360865288 : Int) * 1 * 4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) = N3.frac (-1323237425576997140192482209303816200142557318439173649719706367205615320686873141357137027399568860889524790214555550041725092695360865288) (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4778920946225201172167176289901545919539083774232658836204003861116956389855813571690718629164631148340692382846110874858218843404469557363724741122876228899269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280242417163 : Int) * (234642373324805438332091474688238551276523872340648856177030469920945625011781179315090786503526457335006222573805355558968210355374952081 : Int) * (4778920946225201172167176289901545919539083774232658836204003861116956389855813571690718629164631148340692382846110874858218843404469557363724741122876228899269 : Int) = (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 1918780838389 * 2490602809144978901133772682255912932012266449202411300849287439614603643360822823905727659067493298035237878433724143824027573208922587429682187921 := rfl
  have hBridge32 : ((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) = N3.frac (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203) (4778920946225201172167176289901545919539083774232658836204003861116956389855813571690718629164631148340692382846110874858218843404469557363724741122876228899269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918780838389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280242417163 : Int) * (-280242417163 : Int) * (3681719905768793736115321 : Int) = (78535812377360916968569 : Int) * 1918780838389 * 1918780838389 := rfl
  have hBridge37 : (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) = N3.frac (78535812377360916968569) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082F04LogY ^ 2) = (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogY) := pow_two q11EdgeS000G024082F04LogY
  have hBridge39 : (q11EdgeS000G024082F04LogY ^ 2) = N3.frac (78535812377360916968569) (3681719905768793736115321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681719905768793736115321 - (78535812377360916968569 : Int) * 1) * (3681719905768793736115321 : Int) = (3603184093391432819146752 : Int) * 1 * 3681719905768793736115321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2)) = N3.frac (3603184093391432819146752) (3681719905768793736115321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4778920946225201172167176289901545919539083774232658836204003861116956389855813571690718629164631148340692382846110874858218843404469557363724741122876228899269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681719905768793736115321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4676980427010008112368576432742670260240787805111795166710011649593140926716770373554436227604692397504193281271107056952211898859227008034230977769957467619328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603184093391432819146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 3681719905768793736115321 * (4676980427010008112368576432742670260240787805111795166710011649593140926716770373554436227604692397504193281271107056952211898859227008034230977769957467619328 : Int) = (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 4778920946225201172167176289901545919539083774232658836204003861116956389855813571690718629164631148340692382846110874858218843404469557363724741122876228899269 * (3603184093391432819146752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))) = N3.frac (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203) (4676980427010008112368576432742670260240787805111795166710011649593140926716770373554436227604692397504193281271107056952211898859227008034230977769957467619328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4676980427010008112368576432742670260240787805111795166710011649593140926716770373554436227604692397504193281271107056952211898859227008034230977769957467619328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * (2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 : Int) = (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 1 * 4676980427010008112368576432742670260240787805111795166710011649593140926716770373554436227604692397504193281271107056952211898859227008034230977769957467619328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2)))) = N3.frac (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203) (2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G024082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409634605307 : Int) * 1099511627776 - (819269210613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819269210613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819269210613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819269210613 : Int) = (1 : Int) * 1099511627776 * (819269210613 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) / q11EdgeS000G024082F04LogDown) = N3.frac (1) (819269210613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1323237425576997140192482209303816200142557318439173649719706367205615320686873141357137027399568860889524790214555550041725092695360865288 : Int) * 2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 - (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885) * (55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080 : Int) = (-16217238245152926010262327865835831193953895353583996970499624704307393208623017979121791974985351501465636378413231709815507649589061971037922198114688135205889 : Int) * 4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 * 2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) = N3.frac (-16217238245152926010262327865835831193953895353583996970499624704307393208623017979121791974985351501465636378413231709815507649589061971037922198114688135205889) (55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16217238245152926010262327865835831193953895353583996970499624704307393208623017979121791974985351501465636378413231709815507649589061971037922198114688135205889 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080) * (5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000 : Int) = (20315824938629251759318306275559719040059808146488848175068213304834835074978593080965627582980184248920779090255508532721805853056706790860259029217877320634897201760112432591 : Int) * 55121555032617952752915365100181470924266427703103300179082280155919160922019079402605855539626731827727992243552333171222497379412318308974865095145927296942080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogK : Rat) * L2.lo)) = N3.frac (20315824938629251759318306275559719040059808146488848175068213304834835074978593080965627582980184248920779090255508532721805853056706790860259029217877320634897201760112432591) (5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1323237425576997140192482209303816200142557318439173649719706367205615320686873141357137027399568860889524790214555550041725092695360865288 : Int) * 2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 + (65756745869406508944873049979857203456494369201016273994862162330147567475991348043291778812539031627084335069729188008919910252266523800364736966203 : Int) * 4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885) * (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) = (-113520667694370755934932147109042711864324390334444836957162002511847238891412428586775398970611173502121574211954791395697921504179863414017502532682453747594233 : Int) * 4497615653142028825783110687280643070540364178916275737711088042612080940360710230853905399938486918075021884099965483100873539285718548885 * 2338490213505004056184288216371335130120393902555897583355005824796570463358385186777218113802346198752096640635553528476105949429613504017115488884978733809664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) = N3.frac (-113520667694370755934932147109042711864324390334444836957162002511847238891412428586775398970611173502121574211954791395697921504179863414017502532682453747594233) (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819269210613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-113520667694370755934932147109042711864324390334444836957162002511847238891412428586775398970611173502121574211954791395697921504179863414017502532682453747594233 : Int) * 819269210613 + (1 : Int) * 385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560) * (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) = (-113520667693899786343703860487789768821495750147642371184755138127467203306447051561474573324656732143575566398472586741576628603129420015428210467345849654277113 : Int) * 385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 * 819269210613 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) / q11EdgeS000G024082F04LogDown)) = N3.frac (-113520667693899786343703860487789768821495750147642371184755138127467203306447051561474573324656732143575566398472586741576628603129420015428210467345849654277113) (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-113520667693899786343703860487789768821495750147642371184755138127467203306447051561474573324656732143575566398472586741576628603129420015428210467345849654277113 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560) * (36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000 : Int) = (142210774572519124624726696240284210224369688010458141505144529644904072705468011412772135624936829302915398984637028315392257805868002736124484809577353450439940653828901742423 : Int) * 385850885228325669270407555701270296469864993921723101253575961091434126454133555818240988777387122794095945704866332198557481655886228162824055666021491078594560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) / q11EdgeS000G024082F04LogDown)) + ((q11EdgeS000G024082F04LogK : Rat) * L2.hi)) = N3.frac (142210774572519124624726696240284210224369688010458141505144529644904072705468011412772135624936829302915398984637028315392257805868002736124484809577353450439940653828901742423) (36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249254477982 : Int) * 5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000 ≤ (20315824938629251759318306275559719040059808146488848175068213304834835074978593080965627582980184248920779090255508532721805853056706790860259029217877320634897201760112432591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5181488902437921043479886696017679679371720958185358800503914727873269828760425604442556724612657139823195302891221479092558667988805584287346671434563041688713026905483247616 rfl
  have hInt115 : (20315824938629251759318306275559719040059808146488848175068213304834835074978593080965627582980184248920779090255508532721805853056706790860259029217877320634897201760112432591 : Int) * 1099511627776 < ((4249254477982 : Int)+1) * 5256801131498141551295792112367770283152239580450372713001468673316875545694263401280007890665696318409728264193757359621286142293197470567213544382660608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75312229060220507815905416350090603780518622265013912497553945443605716933837796837451166053039178586532961302535880528727474304391886279866872948097566311286973094516752383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogK : Rat) * L2.lo))) = N3.frac (4249254477982) 1099511627776 := root129_rdn_cert (4249254477982 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249254478047 : Int)-1) * 36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000 < (142210774572519124624726696240284210224369688010458141505144529644904072705468011412772135624936829302915398984637028315392257805868002736124484809577353450439940653828901742423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5989460030873990509556738565001866093968380494691389744723652382654881037192233332158289291849847767390478396508956468713969949807031073232186900674207840253481805875404341247 rfl
  have hInt119 : (142210774572519124624726696240284210224369688010458141505144529644904072705468011412772135624936829302915398984637028315392257805868002736124484809577353450439940653828901742423 : Int) * 1099511627776 ≤ (4249254478047 : Int) * 36797607920486990859070544786574391982065677063152608991010280713218128819859843808960055234659874228868097849356301517349002996052382293970494810678624256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30808147889613000349513806221572525888097296568461219246286628330563247782667610476801765942810026461477619452847345048635033046245351220738307910004416415746518194124595658752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) / q11EdgeS000G024082F04LogDown)) + ((q11EdgeS000G024082F04LogK : Rat) * L2.hi))) = N3.frac (4249254478047) 1099511627776 := root129_rup_cert (4249254478047 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082F04LogPositive.lo = N3.frac (2124627238991) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G024082F04LogPositive.hi = N3.frac (4249254478047) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249254477982 : Int) * 549755813888 = (2124627238991 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogK : Rat) * L2.lo))) = q11EdgeS000G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249254478047 : Int) * 1099511627776 = (4249254478047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082F04LogY * q11EdgeS000G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F04LogY) * q11EdgeS000G024082F04LogP6) / ((1 : Rat) - (q11EdgeS000G024082F04LogY ^ 2))))) + ((q11EdgeS000G024082F04LogUp - q11EdgeS000G024082F04LogDown) / q11EdgeS000G024082F04LogDown)) + ((q11EdgeS000G024082F04LogK : Rat) * L2.hi))) = q11EdgeS000G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082F04LogValue : QI := ⟨((2124627238991 : Rat) / 549755813888), ((4249254478047 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082F04LogValue_exact : logI q11EdgeS000G024082F04LogArgument = q11EdgeS000G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082F04LogArgument q11EdgeS000G024082F04LogK q11EdgeS000G024082F04LogPositive q11EdgeS000G024082F04LogValue q11EdgeS000G024082F04LogK_exact q11EdgeS000G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04LogArgument = N3.frac (1193035912042632956311516698284889347367700841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (1193035912042632956311516698284889347367700841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193035912042632956311516698284889347367700840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F04LogPositive.lo = N3.frac (2124627238991) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G024082F04LogPositive.hi = N3.frac (4249254478047) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082F04LogValue.lo = N3.frac (2124627238991) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G024082F04LogValue.hi = N3.frac (4249254478047) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124627238991 : Int) * 549755813888 = (2124627238991 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G024082F04LogPositive.lo = q11EdgeS000G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249254478047 : Int) * 1099511627776 = (4249254478047 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082F04LogPositive.hi = q11EdgeS000G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082F04AtanMagnitude : Rat := ((34539681633221274506221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082F04AtanReduced : Rat := ((215185311650000000000 : Rat) / 34539681633221274506221)
def q11EdgeS000G024082F04AtanRatio : Rat := ((215185311650000000000 : Rat) / 34539681633221274506221)
def q11EdgeS000G024082F04AtanDown : Rat := ((6850055967 : Rat) / 1099511627776)
def q11EdgeS000G024082F04AtanUp : Rat := ((214064249 : Rat) / 34359738368)
def q11EdgeS000G024082F04AtanIndex : Nat := 0
theorem q11EdgeS000G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082F04AtanArgument = q11EdgeS000G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082F04AtanArgument = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (34539681633221274506221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34539681633221274506221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082F04AtanMagnitude = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34539681633221274506221 : Int) * 215185311650000000000 = (34539681633221274506221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082F04AtanArgument = q11EdgeS000G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082F04AtanMagnitude = q11EdgeS000G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G024082F04AtanMagnitude = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (34539681633221274506221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34324496321571274506220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (34539681633221274506221 : Int) = (215185311650000000000 : Int) * 1 * (34539681633221274506221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082F04AtanMagnitude) = N3.frac (215185311650000000000) (34539681633221274506221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082F04AtanReduced = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hInt14 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 34539681633221274506221 = (215185311650000000000 : Int) * 34539681633221274506221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082F04AtanMagnitude) = q11EdgeS000G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082F04AtanIndex_exact : atIdx q11EdgeS000G024082F04AtanReduced = q11EdgeS000G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G024082F04AtanReduced = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34539681633221274506221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34539681633221274506220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 34539681633221274506221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32818199140021274506220 rfl
  have hBridge13 : q11EdgeS000G024082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082F04AtanIndex]
theorem q11EdgeS000G024082F04AtanRatio_exact : (q11EdgeS000G024082F04AtanReduced - (q11EdgeS000G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082F04AtanReduced * ((q11EdgeS000G024082F04AtanIndex : Rat) / 4)) = q11EdgeS000G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G024082F04AtanReduced = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 34539681633221274506221) * (34539681633221274506221 : Int) = (215185311650000000000 : Int) * 34539681633221274506221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082F04AtanReduced - ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (34539681633221274506221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34539681633221274506221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082F04AtanReduced * ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082F04AtanReduced * ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (34539681633221274506221 : Int) = (215185311650000000000 : Int) * 34539681633221274506221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F04AtanReduced - ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F04AtanReduced * ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (34539681633221274506221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082F04AtanRatio = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hInt35 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34539681633221274506221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 34539681633221274506221 = (215185311650000000000 : Int) * 34539681633221274506221 := rfl
  have hBridge38 : ((q11EdgeS000G024082F04AtanReduced - ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F04AtanReduced * ((q11EdgeS000G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082F04AtanDown_exact : rdn q11EdgeS000G024082F04AtanRatio = q11EdgeS000G024082F04AtanDown := by
  have hBridge1 : q11EdgeS000G024082F04AtanRatio = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hInt2 : 0 < (34539681633221274506221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6850055967 : Int) * 34539681633221274506221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15849659527715860329293 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((6850055967 : Int)+1) * 34539681633221274506221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18690022105505414176927 rfl
  have hBridge5 : (rdn q11EdgeS000G024082F04AtanRatio) = N3.frac (6850055967) 1099511627776 := root129_rdn_cert (6850055967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6850055967 : Int) * 1099511627776 = (6850055967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082F04AtanRatio) = q11EdgeS000G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082F04AtanUp_exact : rup q11EdgeS000G024082F04AtanRatio = q11EdgeS000G024082F04AtanUp := by
  have hBridge1 : q11EdgeS000G024082F04AtanRatio = N3.frac (215185311650000000000) (34539681633221274506221) := rfl
  have hInt2 : 0 < (34539681633221274506221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6850055968 : Int)-1) * 34539681633221274506221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15849659527715860329292 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (6850055968 : Int) * 34539681633221274506221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18690022105505414176928 rfl
  have hBridge5 : (rup q11EdgeS000G024082F04AtanRatio) = N3.frac (6850055968) 1099511627776 := root129_rup_cert (6850055968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F04AtanUp = N3.frac (214064249) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6850055968 : Int) * 34359738368 = (214064249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082F04AtanRatio) = q11EdgeS000G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082F04AtanH0 : Rat := ((994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G024082F04AtanH1 : Rat := ((822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G024082F04AtanH2 : Rat := ((136043452288082847660141798356601499150957674602110612653733206612769993757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082F04AtanH3 : Rat := ((16076032697202357166609414108608008044483966304391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082F04AtanH4 : Rat := ((13297761706360161631022135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F04AtanP1 : Rat := ((46923266751032305089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082F04AtanP2 : Rat := ((2201792962588533816618124635296775297921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082F04AtanP3 : Rat := ((103315318514087464848772375218720535549810933592083339419969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082F04AtanP4 : Rat := ((4847892250104392675003942980573609621647539045924737463568944345126098306922241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082F04AtanP5 : Rat := ((227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082F04AtanP6 : Rat := ((10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082F04AtanH6_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 6 0 = q11EdgeS000G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082F04AtanH5_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 5 1 = q11EdgeS000G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46923266751032305089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH6)) = q11EdgeS000G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 5 0 q11EdgeS000G024082F04AtanH6 q11EdgeS000G024082F04AtanH5 q11EdgeS000G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c24d8e0ce3e2e05 : q11EdgeS000G024082F04AtanH4 = N3.frac (13297761706360161631022135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanH4_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 4 2 = q11EdgeS000G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH4 = N3.frac (13297761706360161631022135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c24d8e0ce3e2e05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46923266751032305089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-46923266751032305089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH5) = N3.frac (-46923266751032305089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-46923266751032305089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297761706360161631022135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH5)) = N3.frac (13297761706360161631022135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297761706360161631022135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297761706360161631022135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH5)) = q11EdgeS000G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 4 1 q11EdgeS000G024082F04AtanH5 q11EdgeS000G024082F04AtanH4 q11EdgeS000G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_66daa443301b1fce : q11EdgeS000G024082F04AtanH3 = N3.frac (16076032697202357166609414108608008044483966304391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanH3_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 3 3 = q11EdgeS000G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH3 = N3.frac (16076032697202357166609414108608008044483966304391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66daa443301b1fce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH4 = N3.frac (13297761706360161631022135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c24d8e0ce3e2e05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46923266751032305089 : Int) * (13297761706360161631022135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-69330491082133375874150181586453104470238335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH4) = N3.frac (-69330491082133375874150181586453104470238335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-69330491082133375874150181586453104470238335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076032697202357166609414108608008044483966304391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH4)) = N3.frac (16076032697202357166609414108608008044483966304391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076032697202357166609414108608008044483966304391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076032697202357166609414108608008044483966304391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH4)) = q11EdgeS000G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 3 2 q11EdgeS000G024082F04AtanH4 q11EdgeS000G024082F04AtanH3 q11EdgeS000G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82c14971a54eb086 : q11EdgeS000G024082F04AtanH2 = N3.frac (136043452288082847660141798356601499150957674602110612653733206612769993757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanH2_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 2 4 = q11EdgeS000G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH2 = N3.frac (136043452288082847660141798356601499150957674602110612653733206612769993757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82c14971a54eb086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH3 = N3.frac (16076032697202357166609414108608008044483966304391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66daa443301b1fce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46923266751032305089 : Int) * (16076032697202357166609414108608008044483966304391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-754339970549143554421840120645313551717091462409424326094177352345799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH3) = N3.frac (-754339970549143554421840120645313551717091462409424326094177352345799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-754339970549143554421840120645313551717091462409424326094177352345799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043452288082847660141798356601499150957674602110612653733206612769993757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH3)) = N3.frac (136043452288082847660141798356601499150957674602110612653733206612769993757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043452288082847660141798356601499150957674602110612653733206612769993757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043452288082847660141798356601499150957674602110612653733206612769993757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH3)) = q11EdgeS000G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 2 3 q11EdgeS000G024082F04AtanH3 q11EdgeS000G024082F04AtanH2 q11EdgeS000G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef0f0d87bdd4d3af : q11EdgeS000G024082F04AtanH1 = N3.frac (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanH1_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 1 5 = q11EdgeS000G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH1 = N3.frac (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0f0d87bdd4d3af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH2 = N3.frac (136043452288082847660141798356601499150957674602110612653733206612769993757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82c14971a54eb086
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46923266751032305089 : Int) * (136043452288082847660141798356601499150957674602110612653733206612769993757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-6383603201445047654978563564804699889015417047633099177272413472807226957490196596691849329373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH2) = N3.frac (-6383603201445047654978563564804699889015417047633099177272413472807226957490196596691849329373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-6383603201445047654978563564804699889015417047633099177272413472807226957490196596691849329373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH2)) = N3.frac (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH2)) = q11EdgeS000G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 1 4 q11EdgeS000G024082F04AtanH2 q11EdgeS000G024082F04AtanH1 q11EdgeS000G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c4f558b4177b694d : q11EdgeS000G024082F04AtanH0 = N3.frac (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanH0_exact : hsum (-q11EdgeS000G024082F04AtanDown ^ 2) 0 6 = q11EdgeS000G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge8 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (-46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F04AtanH0 = N3.frac (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4f558b4177b694d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F04AtanH1 = N3.frac (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0f0d87bdd4d3af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46923266751032305089 : Int) * (822335858019946046579118421184583150022374194856168417132079201771136172744674141169050327922593641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-12862228274936318885113690141490700374459207802554738621742040882293538409803942017446271864954116610436116321227779683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH1) = N3.frac (-12862228274936318885113690141490700374459207802554738621742040882293538409803942017446271864954116610436116321227779683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-12862228274936318885113690141490700374459207802554738621742040882293538409803942017446271864954116610436116321227779683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH1)) = N3.frac (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F04AtanDown ^ 2)) * q11EdgeS000G024082F04AtanH1)) = q11EdgeS000G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F04AtanDown ^ 2) 0 5 q11EdgeS000G024082F04AtanH1 q11EdgeS000G024082F04AtanH0 q11EdgeS000G024082F04AtanH1_exact hBridge33
theorem q11EdgeS000G024082F04AtanP0_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e148c2d1114e2149 : q11EdgeS000G024082F04AtanP1 = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP1_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP1 = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e148c2d1114e2149
  have hBridge2 : q11EdgeS000G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP0 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46923266751032305089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (46923266751032305089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP0 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 0 q11EdgeS000G024082F04AtanP0 q11EdgeS000G024082F04AtanP1 q11EdgeS000G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1401010b637f3aa1 : q11EdgeS000G024082F04AtanP2 = N3.frac (2201792962588533816618124635296775297921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP2_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP2 = N3.frac (2201792962588533816618124635296775297921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1401010b637f3aa1
  have hBridge2 : q11EdgeS000G024082F04AtanP1 = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e148c2d1114e2149
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46923266751032305089 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2201792962588533816618124635296775297921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP1 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (2201792962588533816618124635296775297921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2201792962588533816618124635296775297921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2201792962588533816618124635296775297921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP1 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 1 q11EdgeS000G024082F04AtanP1 q11EdgeS000G024082F04AtanP2 q11EdgeS000G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c01ebafb788ae4e : q11EdgeS000G024082F04AtanP3 = N3.frac (103315318514087464848772375218720535549810933592083339419969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP3_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP3 = N3.frac (103315318514087464848772375218720535549810933592083339419969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c01ebafb788ae4e
  have hBridge2 : q11EdgeS000G024082F04AtanP2 = N3.frac (2201792962588533816618124635296775297921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1401010b637f3aa1
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2201792962588533816618124635296775297921 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (103315318514087464848772375218720535549810933592083339419969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP2 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (103315318514087464848772375218720535549810933592083339419969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103315318514087464848772375218720535549810933592083339419969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (103315318514087464848772375218720535549810933592083339419969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP2 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 2 q11EdgeS000G024082F04AtanP2 q11EdgeS000G024082F04AtanP3 q11EdgeS000G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ce80a834b884142 : q11EdgeS000G024082F04AtanP4 = N3.frac (4847892250104392675003942980573609621647539045924737463568944345126098306922241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP4_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP4 = N3.frac (4847892250104392675003942980573609621647539045924737463568944345126098306922241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ce80a834b884142
  have hBridge2 : q11EdgeS000G024082F04AtanP3 = N3.frac (103315318514087464848772375218720535549810933592083339419969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c01ebafb788ae4e
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103315318514087464848772375218720535549810933592083339419969 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4847892250104392675003942980573609621647539045924737463568944345126098306922241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP3 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (4847892250104392675003942980573609621647539045924737463568944345126098306922241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4847892250104392675003942980573609621647539045924737463568944345126098306922241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4847892250104392675003942980573609621647539045924737463568944345126098306922241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP3 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 3 q11EdgeS000G024082F04AtanP3 q11EdgeS000G024082F04AtanP4 q11EdgeS000G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_60c7a211e8c6d3e5 : q11EdgeS000G024082F04AtanP5 = N3.frac (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP5_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP5 = N3.frac (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60c7a211e8c6d3e5
  have hBridge2 : q11EdgeS000G024082F04AtanP4 = N3.frac (4847892250104392675003942980573609621647539045924737463568944345126098306922241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ce80a834b884142
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4847892250104392675003942980573609621647539045924737463568944345126098306922241 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP4 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP4 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 4 q11EdgeS000G024082F04AtanP4 q11EdgeS000G024082F04AtanP5 q11EdgeS000G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ecde5598e6ee364 : q11EdgeS000G024082F04AtanP6 = N3.frac (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanP6_exact : (q11EdgeS000G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G024082F04AtanP6 = N3.frac (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ecde5598e6ee364
  have hBridge2 : q11EdgeS000G024082F04AtanP5 = N3.frac (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60c7a211e8c6d3e5
  have hBridge3 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850055967 : Int) * (6850055967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (46923266751032305089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F04AtanDown ^ 2) = (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanDown) := pow_two q11EdgeS000G024082F04AtanDown
  have hBridge10 : (q11EdgeS000G024082F04AtanDown ^ 2) = N3.frac (46923266751032305089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227478941231910636676662499118906445720846014484493075548198293716887146592267129579736863311584449 : Int) * (46923266751032305089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F04AtanP5 * (q11EdgeS000G024082F04AtanDown ^ 2)) = N3.frac (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F04AtanP5 * (q11EdgeS000G024082F04AtanDown ^ 2)) = q11EdgeS000G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F04AtanDown ^ 2) 5 q11EdgeS000G024082F04AtanP5 q11EdgeS000G024082F04AtanP6 q11EdgeS000G024082F04AtanP5_exact hBridge19
def q11EdgeS000G024082F04AtanSeries : QI := ⟨((107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Rat) / (5005 * 2 ^ 520)), ((107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G024082F04AtanShifted : QI := ⟨((107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Rat) / (5005 * 2 ^ 520)), ((107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G024082F04AtanPositive : QI := ⟨((512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082F04AtanValue : QI := ⟨((860129429417 : Rat) / 549755813888), ((430064714709 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4837713f16dab578 : q11EdgeS000G024082F04AtanSeries.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95694aacf5fd11b2 : q11EdgeS000G024082F04AtanSeries.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanSeries_exact : atser q11EdgeS000G024082F04AtanRatio = q11EdgeS000G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082F04AtanRatio q11EdgeS000G024082F04AtanDown q11EdgeS000G024082F04AtanUp q11EdgeS000G024082F04AtanH0 q11EdgeS000G024082F04AtanP6 q11EdgeS000G024082F04AtanSeries
    q11EdgeS000G024082F04AtanDown_exact q11EdgeS000G024082F04AtanUp_exact q11EdgeS000G024082F04AtanH0_exact q11EdgeS000G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04AtanDown = N3.frac (6850055967) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082F04AtanUp = N3.frac (214064249) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G024082F04AtanH0 = N3.frac (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4f558b4177b694d
  have hBridge7 : q11EdgeS000G024082F04AtanP6 = N3.frac (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ecde5598e6ee364
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6850055967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6850055967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6850055967 : Int) * (994153340835184870698643767531018080916562271031448497701182110227267040938074055990396014740988110986212285093186557170077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6810006024501042887077368198583211262767386213806045026331168297115942319880287464724904315469525569137161718231287726987072587699459 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) = N3.frac (6810006024501042887077368198583211262767386213806045026331168297115942319880287464724904315469525569137161718231287726987072587699459) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6850055967 : Int) * (10674055039667344085615401225312635866229558713362763936613720931446011122580363335192694597890350260856216769355960961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) = N3.frac (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat)) = N3.frac (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6810006024501042887077368198583211262767386213806045026331168297115942319880287464724904315469525569137161718231287726987072587699459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) - ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat))) = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6810006024501042887077368198583211262767386213806045026331168297115942319880287464724904315469525569137161718231287726987072587699459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (73117874416559712048711938030551932755964002456247443739613228840524546428579986301264738725087459416098134209972263127917104287 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (107026297491756314375564827644381129925339205502110136732216230205275192091425105485864507485317799207104262706065208859796087163324310114385886526653634214687 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) + ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat))) = N3.frac (107026297491756314375564827644381129925339205502110136732216230205275192091425105485864507485317799207104262706065208859796087163324310114385886526653634214687) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((214064249 : Int) * 1099511627776 - (6850055967 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082F04AtanUp - q11EdgeS000G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((107026297491756314375564827644381129925339205502110136732216230205275192091425105485864507485317799207104262706065208859796087163324310114385886526653634214687 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) + ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F04AtanUp - q11EdgeS000G024082F04AtanDown)) = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082F04AtanSeries.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4837713f16dab578
  have hBridge52 : q11EdgeS000G024082F04AtanSeries.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95694aacf5fd11b2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) - ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat))) = q11EdgeS000G024082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanH0) + ((q11EdgeS000G024082F04AtanDown * q11EdgeS000G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F04AtanUp - q11EdgeS000G024082F04AtanDown)) = q11EdgeS000G024082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c457f1fce13871b : q11EdgeS000G024082F04AtanShifted.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3dc0681139207239 : q11EdgeS000G024082F04AtanShifted.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanShifted_exact : atanS q11EdgeS000G024082F04AtanReduced = q11EdgeS000G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082F04AtanReduced q11EdgeS000G024082F04AtanRatio q11EdgeS000G024082F04AtanIndex q11EdgeS000G024082F04AtanSeries q11EdgeS000G024082F04AtanShifted
    q11EdgeS000G024082F04AtanIndex_exact q11EdgeS000G024082F04AtanRatio_exact q11EdgeS000G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04AtanSeries.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4837713f16dab578
  have hBridge5 : q11EdgeS000G024082F04AtanSeries.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95694aacf5fd11b2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082F04AtanSeries.lo) = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082F04AtanSeries.hi) = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082F04AtanShifted.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c457f1fce13871b
  have hBridge17 : q11EdgeS000G024082F04AtanShifted.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dc0681139207239
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082F04AtanSeries.lo) = q11EdgeS000G024082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082F04AtanSeries.hi) = q11EdgeS000G024082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5adac0f7cd28e5ff : q11EdgeS000G024082F04AtanPositive.lo = N3.frac (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1653a2662314888 : q11EdgeS000G024082F04AtanPositive.hi = N3.frac (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F04AtanPositive_exact : atanP q11EdgeS000G024082F04AtanMagnitude = q11EdgeS000G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082F04AtanMagnitude q11EdgeS000G024082F04AtanReduced q11EdgeS000G024082F04AtanShifted q11EdgeS000G024082F04AtanPositive
    q11EdgeS000G024082F04AtanReduced_exact q11EdgeS000G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04AtanMagnitude = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (34539681633221274506221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34324496321571274506220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082F04AtanShifted.lo = N3.frac (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c457f1fce13871b
  have hBridge24 : q11EdgeS000G024082F04AtanShifted.hi = N3.frac (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dc0681139207239
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (107026297507380665869896368762446024060454002862381870436254410815325272674350091038657434414019931252937040021720142650058727310916027232660724394611616545567 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F04AtanShifted.hi) = N3.frac (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (107026297491756314375564827588080366624588227224601944448691241983182910200114573806362321278113898457097673254091360041478743412928746772707243918157463913697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F04AtanShifted.lo) = N3.frac (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082F04AtanPositive.lo = N3.frac (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5adac0f7cd28e5ff
  have hBridge46 : q11EdgeS000G024082F04AtanPositive.hi = N3.frac (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1653a2662314888
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F04AtanShifted.hi) = q11EdgeS000G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F04AtanShifted.lo) = q11EdgeS000G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082F04AtanValue_exact : atanI q11EdgeS000G024082F04AtanArgument = q11EdgeS000G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082F04AtanArgument q11EdgeS000G024082F04AtanMagnitude q11EdgeS000G024082F04AtanPositive q11EdgeS000G024082F04AtanValue
    q11EdgeS000G024082F04AtanMagnitude_exact q11EdgeS000G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04AtanArgument = N3.frac (34539681633221274506221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (34539681633221274506221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34539681633221274506221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F04AtanPositive.lo = N3.frac (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5adac0f7cd28e5ff
  have hBridge10 : q11EdgeS000G024082F04AtanPositive.hi = N3.frac (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1653a2662314888
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720258858834 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267499671523354011436370860032444919078903262840827641634028625989968266966878668132540717945426482120496265866227088579987986458011332967805099055613638648901416527748661248 rfl
  have hInt13 : (512655812676865290102649875641852201477025950531966742175867510292037825259303254830062228292735187559018671321402161448568718279734285506443544872095270978698487667360406173 : Int) * 1099511627776 < ((1720258858834 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60166728327049789751949428619997756057982605968083143793248839956454726053229254811274618296396524010307491214941674528034660922231794876833086556082898951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082F04AtanPositive.lo) = N3.frac (1720258858834) 1099511627776 := root129_rdn_cert (1720258858834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720258858836 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267499673324719095952179275286749693522699003770044328801488777412767439567972123521505209877948563660352775039373962005945317396624409733354622041710452927319828135344603135 rfl
  have hInt17 : (512655812677163300958901159705129444356790065090878749672103300125587047660145611345285811937948680985303898034037301538132725161338922360541730780437644009124033026571232611 : Int) * 1099511627776 ≤ (1720258858836 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60166726525684705236141013365692981614186865038866456625788688533655553452135799422310126363874442470450982041794801102077329983618718111283563569986084672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082F04AtanPositive.hi) = N3.frac (1720258858836) 1099511627776 := root129_rup_cert (1720258858836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082F04AtanValue.lo = N3.frac (860129429417) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G024082F04AtanValue.hi = N3.frac (430064714709) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720258858834 : Int) * 549755813888 = (860129429417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082F04AtanPositive.lo) = q11EdgeS000G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720258858836 : Int) * 274877906944 = (430064714709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082F04AtanPositive.hi) = q11EdgeS000G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082F04 : EV := ⟨⟨((7152941875737 : Rat) / 1099511627776), ((7152941875963 : Rat) / 1099511627776)⟩, ⟨((2124627238991 : Rat) / 1099511627776), ((4249254478047 : Rat) / 2199023255552)⟩, ⟨((860129429417 : Rat) / 549755813888), ((430064714709 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G024082F04AtU_exact : edge q11EdgeS000G024082F04U q11EdgeS000G024082Y = q11EdgeS000G024082F04 := by
  refine q11Edge082_exact q11EdgeS000G024082F04U q11EdgeS000G024082Y q11EdgeS000G024082F04LogArgument q11EdgeS000G024082F04AtanArgument q11EdgeS000G024082F04LogValue q11EdgeS000G024082F04AtanValue q11EdgeS000G024082F04
    q11EdgeS000G024082F04LogArgument_exact q11EdgeS000G024082F04AtanArgument_exact q11EdgeS000G024082F04LogValue_exact q11EdgeS000G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F04U = N3.frac (34539681633221274506221) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (34539681633221274506221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34539681633221274506221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082F04LogValue.lo = N3.frac (2124627238991) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G024082F04LogValue.hi = N3.frac (4249254478047) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124627238991 : Int) * (1099511627776 : Int) = (2124627238991 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) = N3.frac (2124627238991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249254478047 : Int) * (2199023255552 : Int) = (4249254478047 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) = N3.frac (4249254478047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082F04AtanValue.lo = N3.frac (860129429417) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G024082F04AtanValue.hi = N3.frac (430064714709) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124627238991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025115611215 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025115611215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099899969541005367176807317504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34539681633221274506221 : Int) * (1025115611215 : Int) * (1099899969541005367176807317504000 : Int) = (7081433369722227252957207546973703 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (7081433369722227252957207546973703) (1099899969541005367176807317504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (860129429417 : Int) * (4296484256019552215534403584 : Int) = (289198780200677848137578125 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.lo) = N3.frac (289198780200677848137578125) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099899969541005367176807317504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099899969541005367176807317504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7081433369722227252957207546973703 : Int) * 4296484256019552215534403584 + (289198780200677848137578125 : Int) * 1099899969541005367176807317504000) * (1099899969541005367176807317504000 : Int) = (7155468257453600782080427546973703 : Int) * 1099899969541005367176807317504000 * 4296484256019552215534403584 := rfl
  have hBridge57 : ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.lo)) = N3.frac (7155468257453600782080427546973703) (1099899969541005367176807317504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249254478047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050231222495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050231222495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34539681633221274506221 : Int) * (2050231222495 : Int) * (2199799939082010734353614635008000 : Int) = (14162866739893470367146291662528279 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (14162866739893470367146291662528279) (2199799939082010734353614635008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (430064714709 : Int) * (2148242128009776107767201792 : Int) = (144599390100507037593515625 : Int) * 1000353194777749529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.hi) = N3.frac (144599390100507037593515625) (2148242128009776107767201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (129399996416588866726683213824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14162866739893470367146291662528279 : Int) * 2148242128009776107767201792 + (144599390100507037593515625 : Int) * 2199799939082010734353614635008000) * (129399996416588866726683213824000 : Int) = (841819795020964092567179509560487 : Int) * 2199799939082010734353614635008000 * 2148242128009776107767201792 := rfl
  have hBridge77 : ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.hi)) = N3.frac (841819795020964092567179509560487) (129399996416588866726683213824000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099899969541005367176807317504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7152941875737 : Int) * 1099899969541005367176807317504000 ≤ (7155468257453600782080427546973703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598742667260998132997815195926528 rfl
  have hInt80 : (7155468257453600782080427546973703 : Int) * 1099511627776 < ((7152941875737 : Int)+1) * 1099899969541005367176807317504000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501157302280007234178992121577471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.lo))) = N3.frac (7152941875737) 1099511627776 := root129_rdn_cert (7152941875737 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (129399996416588866726683213824000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7152941875963 : Int)-1) * 129399996416588866726683213824000 < (841819795020964092567179509560487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7643442541255377706684002598911 rfl
  have hInt84 : (841819795020964092567179509560487 : Int) * 1099511627776 ≤ (7152941875963 : Int) * 129399996416588866726683213824000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121756553875333489019999211225088 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.hi))) = N3.frac (7152941875963) 1099511627776 := root129_rup_cert (7152941875963 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082F04.g.lo = N3.frac (7152941875737) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7152941875737 : Int) * 1099511627776 = (7152941875737 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.lo))) = q11EdgeS000G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082F04.g.hi = N3.frac (7152941875963) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7152941875963 : Int) * 1099511627776 = (7152941875963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F04AtanValue.hi))) = q11EdgeS000G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082F04.l.lo = N3.frac (2124627238991) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124627238991 : Int) * 1099511627776 = (2124627238991 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.lo) = q11EdgeS000G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082F04.l.hi = N3.frac (4249254478047) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249254478047 : Int) * 2199023255552 = (4249254478047 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F04LogValue.hi) = q11EdgeS000G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082F04.a.lo = N3.frac (860129429417) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860129429417 : Int) * 549755813888 = (860129429417 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G024082F04AtanValue.lo = q11EdgeS000G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082F04.a.hi = N3.frac (430064714709) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430064714709 : Int) * 274877906944 = (430064714709 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G024082F04AtanValue.hi = q11EdgeS000G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082F04_exact : edge (q11EdgeS000G024082X + frequencyEdge 4) q11EdgeS000G024082Y = q11EdgeS000G024082F04 := by
  rw [q11EdgeS000G024082F04U_exact]
  exact q11EdgeS000G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
