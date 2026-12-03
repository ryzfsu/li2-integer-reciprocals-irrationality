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
def q11EdgeS000G024082P06U : Rat := ((7029968776833162458721 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082P06LogArgument : Rat := ((49466765721599057942704697473614022028955841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082P06AtanArgument : Rat := ((7029968776833162458721 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082P06U_exact : q11EdgeS000G024082X - pinnedEdge 6 = q11EdgeS000G024082P06U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (32 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (7029968776833162458721 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 6) = N3.frac (7029968776833162458721) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P06U = N3.frac (7029968776833162458721) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7029968776833162458721 : Int) * 5001765973888747645000 = (7029968776833162458721 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 6) = q11EdgeS000G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P06LogArgument_exact : q11EdgeS000G024082P06U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P06LogArgument := by
  have hBridge1 : q11EdgeS000G024082P06U = N3.frac (7029968776833162458721) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7029968776833162458721 : Int) * (7029968776833162458721 : Int) * (25017662857551252188479639546493046025000000 : Int) = (49420461003249150316982197473614022028955841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082P06U * q11EdgeS000G024082P06U) = N3.frac (49420461003249150316982197473614022028955841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06U ^ 2) = (q11EdgeS000G024082P06U * q11EdgeS000G024082P06U) := pow_two q11EdgeS000G024082P06U
  have hBridge8 : (q11EdgeS000G024082P06U ^ 2) = N3.frac (49420461003249150316982197473614022028955841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49420461003249150316982197473614022028955841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P06U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P06LogArgument = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 = (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P06U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P06AtanArgument_exact : q11EdgeS000G024082P06U / q11EdgeS000G024082Y = q11EdgeS000G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P06U = N3.frac (7029968776833162458721) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7029968776833162458721 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (7029968776833162458721 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P06U / q11EdgeS000G024082Y) = N3.frac (7029968776833162458721) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P06AtanArgument = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7029968776833162458721 : Int) * 215185311650000000000 = (7029968776833162458721 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P06U / q11EdgeS000G024082Y) = q11EdgeS000G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P06LogK : Int := 1
def q11EdgeS000G024082P06LogDown : Rat := ((1087017688443 : Rat) / 1099511627776)
def q11EdgeS000G024082P06LogUp : Rat := ((271754422111 : Rat) / 274877906944)
def q11EdgeS000G024082P06LogY : Rat := ((-12493939333 : Rat) / 2186529316219)
theorem q11EdgeS000G024082P06LogK_exact : logRed q11EdgeS000G024082P06LogArgument = q11EdgeS000G024082P06LogK := by
  have hBridge1 : q11EdgeS000G024082P06LogArgument = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3765159796690754738186091710173965814405761 : Int) * 49466765721599057942704697473614022028955841 + (-7444751279437276060770991015177166382301469 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P06LogArgument.num = (49466765721599057942704697473614022028955841 : Int) ∧ q11EdgeS000G024082P06LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (3765159796690754738186091710173965814405761) (-7444751279437276060770991015177166382301469) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49466765721599057942704697473614022028955841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49466765721599057942704697473614022028955841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49466765721599057942704697473614022028955841 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49466765721599057942704697473614022028955841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (49466765721599057942704697473614022028955841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50035325715102504376959279092986092050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50035325715102504376959279092986092049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49466765721599057942704697473614022028955841 : Int) * 3 ≤ (4 : Int) * 50035325715102504376959279092986092050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51741005695612843679723023951102302113132477 rfl
  have hBridge42 : (q11EdgeS000G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50035325715102504376959279092986092050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50035325715102504376959279092986092049999999 rfl
  have hInt45 : (2 : Int) * 50035325715102504376959279092986092050000000 ≤ (49466765721599057942704697473614022028955841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48329645734592165074195534234869881986867523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49466765721599057942704697473614022028955841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G024082P06LogDown_exact : rdn (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK) = q11EdgeS000G024082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogArgument = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50035325715102504376959279092986092050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49466765721599057942704697473614022028955841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK) = N3.frac (49466765721599057942704697473614022028955841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50035325715102504376959279092986092050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087017688443 : Int) * 50035325715102504376959279092986092050000000 ≤ (49466765721599057942704697473614022028955841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46099157568818194497548736056539765383039616 rfl
  have hInt18 : (49466765721599057942704697473614022028955841 : Int) * 1099511627776 < ((1087017688443 : Int)+1) * 50035325715102504376959279092986092050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3936168146284309879410543036446326666960383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK)) = N3.frac (1087017688443) 1099511627776 := root129_rdn_cert (1087017688443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P06LogDown = N3.frac (1087017688443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087017688443 : Int) * 1099511627776 = (1087017688443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK)) = q11EdgeS000G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P06LogUp_exact : rup (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK) = q11EdgeS000G024082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogArgument = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50035325715102504376959279092986092050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49466765721599057942704697473614022028955841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (49466765721599057942704697473614022028955841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK) = N3.frac (49466765721599057942704697473614022028955841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50035325715102504376959279092986092050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087017688444 : Int)-1) * 50035325715102504376959279092986092050000000 < (49466765721599057942704697473614022028955841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46099157568818194497548736056539765383039615 rfl
  have hInt18 : (49466765721599057942704697473614022028955841 : Int) * 1099511627776 ≤ (1087017688444 : Int) * 50035325715102504376959279092986092050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3936168146284309879410543036446326666960384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK)) = N3.frac (1087017688444) 1099511627776 := root129_rup_cert (1087017688444 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P06LogUp = N3.frac (271754422111) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087017688444 : Int) * 274877906944 = (271754422111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P06LogArgument / pow2z q11EdgeS000G024082P06LogK)) = q11EdgeS000G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P06LogY_exact : logCoordinate q11EdgeS000G024082P06LogDown = q11EdgeS000G024082P06LogY := by
  have hBridge1 : q11EdgeS000G024082P06LogDown = N3.frac (1087017688443) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087017688443 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12493939333 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P06LogDown - (1 : Rat)) = N3.frac (-12493939333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087017688443 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186529316219 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P06LogDown + (1 : Rat)) = N3.frac (2186529316219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12493939333 : Int) * 1099511627776 * (2186529316219 : Int) = (-12493939333 : Int) * 1099511627776 * (2186529316219 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P06LogDown - (1 : Rat)) / (q11EdgeS000G024082P06LogDown + (1 : Rat))) = N3.frac (-12493939333) (2186529316219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P06LogDown = ((q11EdgeS000G024082P06LogDown - (1 : Rat)) / (q11EdgeS000G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P06LogDown = N3.frac (-12493939333) (2186529316219) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt23 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12493939333 : Int) * 2186529316219 = (-12493939333 : Int) * 2186529316219 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P06LogDown = q11EdgeS000G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P06LogH0 : Rat := ((8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628 : Rat) / 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465)
def q11EdgeS000G024082P06LogH1 : Rat := ((603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467 : Rat) / 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065)
def q11EdgeS000G024082P06LogH2 : Rat := ((75731261427022782703234161850922535902665619375816847210156497609569381991008 : Rat) / 378647476209304393985899814767137538396511893259323921541016562742073756979665)
def q11EdgeS000G024082P06LogH3 : Rat := ((2262910835109194345993017752091686840978343801931135 : Rat) / 15839973583066897683534328599426314344454731416430053)
def q11EdgeS000G024082P06LogH4 : Rat := ((52591419844216914821379572 : Rat) / 473310134617827641949140139)
def q11EdgeS000G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P06LogP1 : Rat := ((156098520056684484889 : Rat) / 4780910450685127696455961)
def q11EdgeS000G024082P06LogP2 : Rat := ((24366747963887128399483659387131269342321 : Rat) / 22857104737470270827610863779835951434999612433521)
def q11EdgeS000G024082P06LogP3 : Rat := ((3803613295757010746962399441977432435989946903014183692687369 : Rat) / 109277770911776159880490567032362925944159276553917437674175054182416668681)
def q11EdgeS000G024082P06LogP4 : Rat := ((593738406335597517611862812043503810477977247635988218416452967674687387881667041 : Rat) / 522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441)
def q11EdgeS000G024082P06LogP5 : Rat := ((92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449 : Rat) / 2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801)
def q11EdgeS000G024082P06LogP6 : Rat := ((14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161 : Rat) / 11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761)
theorem q11EdgeS000G024082P06LogH6_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 6 0 = q11EdgeS000G024082P06LogH6 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P06LogH5_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 5 1 = q11EdgeS000G024082P06LogH5 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4780910450685127696455961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH6)) = q11EdgeS000G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 5 0 q11EdgeS000G024082P06LogH6 q11EdgeS000G024082P06LogH5 q11EdgeS000G024082P06LogH6_exact hBridge32
theorem q11EdgeS000G024082P06LogH4_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 4 2 = q11EdgeS000G024082P06LogH4 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH4 = N3.frac (52591419844216914821379572) (473310134617827641949140139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52590014957536404661015571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (1 : Int) * (52590014957536404661015571 : Int) = (156098520056684484889 : Int) * 4780910450685127696455961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH5) = N3.frac (156098520056684484889) (52590014957536404661015571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52590014957536404661015571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473310134617827641949140139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52590014957536404661015571 + (156098520056684484889 : Int) * 9) * (473310134617827641949140139 : Int) = (52591419844216914821379572 : Int) * 9 * 52590014957536404661015571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH5)) = N3.frac (52591419844216914821379572) (473310134617827641949140139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473310134617827641949140139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473310134617827641949140139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52591419844216914821379572 : Int) * 473310134617827641949140139 = (52591419844216914821379572 : Int) * 473310134617827641949140139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH5)) = q11EdgeS000G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 4 1 q11EdgeS000G024082P06LogH5 q11EdgeS000G024082P06LogH4 q11EdgeS000G024082P06LogH5_exact hBridge32
theorem q11EdgeS000G024082P06LogH3_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 3 3 = q11EdgeS000G024082P06LogH3 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH3 = N3.frac (2262910835109194345993017752091686840978343801931135) (15839973583066897683534328599426314344454731416430053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH4 = N3.frac (52591419844216914821379572) (473310134617827641949140139) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473310134617827641949140139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2262853369009556811933475514203759192064961630918579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (52591419844216914821379572 : Int) * (2262853369009556811933475514203759192064961630918579 : Int) = (8209442805362008506033983989664130483167287508 : Int) * 4780910450685127696455961 * 473310134617827641949140139 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH4) = N3.frac (8209442805362008506033983989664130483167287508) (2262853369009556811933475514203759192064961630918579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2262853369009556811933475514203759192064961630918579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15839973583066897683534328599426314344454731416430053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2262853369009556811933475514203759192064961630918579 + (8209442805362008506033983989664130483167287508 : Int) * 7) * (15839973583066897683534328599426314344454731416430053 : Int) = (2262910835109194345993017752091686840978343801931135 : Int) * 7 * 2262853369009556811933475514203759192064961630918579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH4)) = N3.frac (2262910835109194345993017752091686840978343801931135) (15839973583066897683534328599426314344454731416430053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15839973583066897683534328599426314344454731416430053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15839973583066897683534328599426314344454731416430053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2262910835109194345993017752091686840978343801931135 : Int) * 15839973583066897683534328599426314344454731416430053 = (2262910835109194345993017752091686840978343801931135 : Int) * 15839973583066897683534328599426314344454731416430053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH4)) = q11EdgeS000G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 3 2 q11EdgeS000G024082P06LogH4 q11EdgeS000G024082P06LogH3 q11EdgeS000G024082P06LogH4_exact hBridge32
theorem q11EdgeS000G024082P06LogH2_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 2 4 = q11EdgeS000G024082P06LogH2 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH2 = N3.frac (75731261427022782703234161850922535902665619375816847210156497609569381991008) (378647476209304393985899814767137538396511893259323921541016562742073756979665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH3 = N3.frac (2262910835109194345993017752091686840978343801931135) (15839973583066897683534328599426314344454731416430053) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15839973583066897683534328599426314344454731416430053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75729495241860878797179962953427507679302378651864784308203312548414751395933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (2262910835109194345993017752091686840978343801931135 : Int) * (75729495241860878797179962953427507679302378651864784308203312548414751395933 : Int) = (353237032380781210839779499005644672648144790412580390637012230926119015 : Int) * 4780910450685127696455961 * 15839973583066897683534328599426314344454731416430053 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH3) = N3.frac (353237032380781210839779499005644672648144790412580390637012230926119015) (75729495241860878797179962953427507679302378651864784308203312548414751395933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75729495241860878797179962953427507679302378651864784308203312548414751395933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378647476209304393985899814767137538396511893259323921541016562742073756979665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75729495241860878797179962953427507679302378651864784308203312548414751395933 + (353237032380781210839779499005644672648144790412580390637012230926119015 : Int) * 5) * (378647476209304393985899814767137538396511893259323921541016562742073756979665 : Int) = (75731261427022782703234161850922535902665619375816847210156497609569381991008 : Int) * 5 * 75729495241860878797179962953427507679302378651864784308203312548414751395933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH3)) = N3.frac (75731261427022782703234161850922535902665619375816847210156497609569381991008) (378647476209304393985899814767137538396511893259323921541016562742073756979665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378647476209304393985899814767137538396511893259323921541016562742073756979665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378647476209304393985899814767137538396511893259323921541016562742073756979665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75731261427022782703234161850922535902665619375816847210156497609569381991008 : Int) * 378647476209304393985899814767137538396511893259323921541016562742073756979665 = (75731261427022782703234161850922535902665619375816847210156497609569381991008 : Int) * 378647476209304393985899814767137538396511893259323921541016562742073756979665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH3)) = q11EdgeS000G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 2 3 q11EdgeS000G024082P06LogH3 q11EdgeS000G024082P06LogH2 q11EdgeS000G024082P06LogH3_exact hBridge32
theorem q11EdgeS000G024082P06LogH1_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 1 5 = q11EdgeS000G024082P06LogH1 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH1 = N3.frac (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467) (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH2 = N3.frac (75731261427022782703234161850922535902665619375816847210156497609569381991008) (378647476209304393985899814767137538396511893259323921541016562742073756979665) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378647476209304393985899814767137538396511893259323921541016562742073756979665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (75731261427022782703234161850922535902665619375816847210156497609569381991008 : Int) * (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) = (11821537830784131930241433380769675907920165996532542916899873932953056162185802363426361709878112 : Int) * 4780910450685127696455961 * 378647476209304393985899814767137538396511893259323921541016562742073756979665 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH2) = N3.frac (11821537830784131930241433380769675907920165996532542916899873932953056162185802363426361709878112) (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 + (11821537830784131930241433380769675907920165996532542916899873932953056162185802363426361709878112 : Int) * 3) * (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) = (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467 : Int) * 3 * 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH2)) = N3.frac (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467) (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467 : Int) * 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 = (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467 : Int) * 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH2)) = q11EdgeS000G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 1 4 q11EdgeS000G024082P06LogH2 q11EdgeS000G024082P06LogH1 q11EdgeS000G024082P06LogH2_exact hBridge32
theorem q11EdgeS000G024082P06LogH0_exact : hsum (q11EdgeS000G024082P06LogY ^ 2) 0 6 = q11EdgeS000G024082P06LogH0 := by
  have hBridge1 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt2 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge6 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge8 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P06LogH0 = N3.frac (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628) (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P06LogH1 = N3.frac (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467) (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065) := rfl
  have hInt19 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156098520056684484889 : Int) * (603438380249367996659346772162506973433108099389509473689782458767985326767469093917440257231058222467 : Int) * (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) = (94195838102329168960576911559781482629844045702641472881102140822134349747849439518377755413125150635503641632909861801163 : Int) * 4780910450685127696455961 * 1810279676134611637582249592187378611271600537670538823440596676682157121133920724345230492608045033065 := rfl
  have hBridge23 : ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH1) = N3.frac (94195838102329168960576911559781482629844045702641472881102140822134349747849439518377755413125150635503641632909861801163) (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 + (94195838102329168960576911559781482629844045702641472881102140822134349747849439518377755413125150635503641632909861801163 : Int) * 1) * (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) = (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628 : Int) * 1 * 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH1)) = N3.frac (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628) (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628 : Int) * 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 = (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628 : Int) * 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P06LogY ^ 2) * q11EdgeS000G024082P06LogH1)) = q11EdgeS000G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 0 5 q11EdgeS000G024082P06LogH1 q11EdgeS000G024082P06LogH0 q11EdgeS000G024082P06LogH1_exact hBridge32
theorem q11EdgeS000G024082P06LogP0_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P06LogP0 := by
  have hBridge1 : q11EdgeS000G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P06LogP1_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P06LogP1 := by
  have hBridge1 : q11EdgeS000G024082P06LogP1 = N3.frac (156098520056684484889) (4780910450685127696455961) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (156098520056684484889 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 1 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP0 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156098520056684484889 : Int) * 4780910450685127696455961 = (156098520056684484889 : Int) * 4780910450685127696455961 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP0 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 0 q11EdgeS000G024082P06LogP0 q11EdgeS000G024082P06LogP1 q11EdgeS000G024082P06LogP0_exact hBridge19
theorem q11EdgeS000G024082P06LogP2_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P06LogP2 := by
  have hBridge1 : q11EdgeS000G024082P06LogP2 = N3.frac (24366747963887128399483659387131269342321) (22857104737470270827610863779835951434999612433521) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP1 = N3.frac (156098520056684484889) (4780910450685127696455961) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22857104737470270827610863779835951434999612433521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156098520056684484889 : Int) * (156098520056684484889 : Int) * (22857104737470270827610863779835951434999612433521 : Int) = (24366747963887128399483659387131269342321 : Int) * 4780910450685127696455961 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP1 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (24366747963887128399483659387131269342321) (22857104737470270827610863779835951434999612433521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22857104737470270827610863779835951434999612433521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22857104737470270827610863779835951434999612433521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24366747963887128399483659387131269342321 : Int) * 22857104737470270827610863779835951434999612433521 = (24366747963887128399483659387131269342321 : Int) * 22857104737470270827610863779835951434999612433521 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP1 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 1 q11EdgeS000G024082P06LogP1 q11EdgeS000G024082P06LogP2 q11EdgeS000G024082P06LogP1_exact hBridge19
theorem q11EdgeS000G024082P06LogP3_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P06LogP3 := by
  have hBridge1 : q11EdgeS000G024082P06LogP3 = N3.frac (3803613295757010746962399441977432435989946903014183692687369) (109277770911776159880490567032362925944159276553917437674175054182416668681) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP2 = N3.frac (24366747963887128399483659387131269342321) (22857104737470270827610863779835951434999612433521) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (22857104737470270827610863779835951434999612433521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109277770911776159880490567032362925944159276553917437674175054182416668681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24366747963887128399483659387131269342321 : Int) * (156098520056684484889 : Int) * (109277770911776159880490567032362925944159276553917437674175054182416668681 : Int) = (3803613295757010746962399441977432435989946903014183692687369 : Int) * 22857104737470270827610863779835951434999612433521 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP2 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (3803613295757010746962399441977432435989946903014183692687369) (109277770911776159880490567032362925944159276553917437674175054182416668681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109277770911776159880490567032362925944159276553917437674175054182416668681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109277770911776159880490567032362925944159276553917437674175054182416668681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3803613295757010746962399441977432435989946903014183692687369 : Int) * 109277770911776159880490567032362925944159276553917437674175054182416668681 = (3803613295757010746962399441977432435989946903014183692687369 : Int) * 109277770911776159880490567032362925944159276553917437674175054182416668681 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP2 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 2 q11EdgeS000G024082P06LogP2 q11EdgeS000G024082P06LogP3 q11EdgeS000G024082P06LogP2_exact hBridge19
theorem q11EdgeS000G024082P06LogP4_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P06LogP4 := by
  have hBridge1 : q11EdgeS000G024082P06LogP4 = N3.frac (593738406335597517611862812043503810477977247635988218416452967674687387881667041) (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP3 = N3.frac (3803613295757010746962399441977432435989946903014183692687369) (109277770911776159880490567032362925944159276553917437674175054182416668681) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (109277770911776159880490567032362925944159276553917437674175054182416668681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3803613295757010746962399441977432435989946903014183692687369 : Int) * (156098520056684484889 : Int) * (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 : Int) = (593738406335597517611862812043503810477977247635988218416452967674687387881667041 : Int) * 109277770911776159880490567032362925944159276553917437674175054182416668681 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP3 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (593738406335597517611862812043503810477977247635988218416452967674687387881667041) (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (593738406335597517611862812043503810477977247635988218416452967674687387881667041 : Int) * 522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 = (593738406335597517611862812043503810477977247635988218416452967674687387881667041 : Int) * 522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP3 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 3 q11EdgeS000G024082P06LogP3 q11EdgeS000G024082P06LogP4 q11EdgeS000G024082P06LogP3_exact hBridge19
theorem q11EdgeS000G024082P06LogP5_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P06LogP5 := by
  have hBridge1 : q11EdgeS000G024082P06LogP5 = N3.frac (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449) (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP4 = N3.frac (593738406335597517611862812043503810477977247635988218416452967674687387881667041) (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (593738406335597517611862812043503810477977247635988218416452967674687387881667041 : Int) * (156098520056684484889 : Int) * (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 : Int) = (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449 : Int) * 522447236979685898292135524440801908014891930063647568092524293414763959923209444255477775644457441 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP4 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449) (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449 : Int) * 2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 = (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449 : Int) * 2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP4 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 4 q11EdgeS000G024082P06LogP4 q11EdgeS000G024082P06LogP5 q11EdgeS000G024082P06LogP4_exact hBridge19
theorem q11EdgeS000G024082P06LogP6_exact : (q11EdgeS000G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P06LogP6 := by
  have hBridge1 : q11EdgeS000G024082P06LogP6 = N3.frac (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161) (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761) := rfl
  have hBridge2 : q11EdgeS000G024082P06LogP5 = N3.frac (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449) (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801) := rfl
  have hBridge3 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hInt4 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge8 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge10 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge9.trans hBridge8
  have hInt11 : (2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92681686529801151536834838752884669366393779905304080793153037043036002466129182939056557105693843449 : Int) * (156098520056684484889 : Int) * (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 : Int) = (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161 : Int) * 2497773455207749820854181644536335957059394289552161143924514092272496293046573903175420180720084489475822393783008395255801 * 4780910450685127696455961 := rfl
  have hBridge15 : (q11EdgeS000G024082P06LogP5 * (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161) (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161 : Int) * 11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 = (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161 : Int) * 11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 := rfl
  have hBridge19 : (q11EdgeS000G024082P06LogP5 * (q11EdgeS000G024082P06LogY ^ 2)) = q11EdgeS000G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06LogY ^ 2) 5 q11EdgeS000G024082P06LogP5 q11EdgeS000G024082P06LogP6 q11EdgeS000G024082P06LogP5_exact hBridge19
def q11EdgeS000G024082P06LogPositive : QI := ⟨((749557917693 : Rat) / 1099511627776), ((749557917695 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P06LogPositive_exact : logPos q11EdgeS000G024082P06LogArgument q11EdgeS000G024082P06LogK = q11EdgeS000G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P06LogArgument q11EdgeS000G024082P06LogK q11EdgeS000G024082P06LogDown q11EdgeS000G024082P06LogUp q11EdgeS000G024082P06LogY q11EdgeS000G024082P06LogH0 q11EdgeS000G024082P06LogP6 q11EdgeS000G024082P06LogPositive
    q11EdgeS000G024082P06LogDown_exact q11EdgeS000G024082P06LogUp_exact q11EdgeS000G024082P06LogY_exact q11EdgeS000G024082P06LogH0_exact q11EdgeS000G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06LogDown = N3.frac (1087017688443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P06LogUp = N3.frac (271754422111) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G024082P06LogY = N3.frac (-12493939333) (2186529316219) := rfl
  have hBridge7 : q11EdgeS000G024082P06LogH0 = N3.frac (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628) (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465) := rfl
  have hBridge8 : q11EdgeS000G024082P06LogP6 = N3.frac (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161) (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087017688443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087017688442 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186529316219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186529316218 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12493939333 : Int) * 1 < (0 : Int) * 2186529316219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12493939332 rfl
  have hBridge16 : q11EdgeS000G024082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P06LogY) = N3.frac (12493939333) (2186529316219) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12493939333) (2186529316219))
  have hInt18 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12493939333 : Int) * (8654879218132955458428699975229963872693431057343941005171322431865021789756126423942349303950505881184360098099756999423151628 : Int) * (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) = (-108133535885795619025599380996581771349213462938073243033741541735103608285936124405813950893052397714177101254084292532834972435892184124 : Int) * 2186529316219 * 8654785022294853129259739398318404091210801213298238363698441329724199655406378574502830926195092756033724594458124089561350465 := rfl
  have hBridge22 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0) = N3.frac (-108133535885795619025599380996581771349213462938073243033741541735103608285936124405813950893052397714177101254084292532834972435892184124) (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-108133535885795619025599380996581771349213462938073243033741541735103608285936124405813950893052397714177101254084292532834972435892184124 : Int) * (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) = (-216267071771591238051198761993163542698426925876146486067483083470207216571872248811627901786104795428354202508168585065669944871784368248 : Int) * 1 * 18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) = N3.frac (-216267071771591238051198761993163542698426925876146486067483083470207216571872248811627901786104795428354202508168585065669944871784368248) (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26110726736049989729077597330511277442010971797225964810110393121498744324180782325308611465828716987306899006730481060185497463786341926924694696444590028743659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12493939333 : Int) * (14467474103659509308781192036228456162960049426282816583237416234592614754609547110070245165125160554674663724845172142161 : Int) * (26110726736049989729077597330511277442010971797225964810110393121498744324180782325308611465828716987306899006730481060185497463786341926924694696444590028743659 : Int) = (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 2186529316219 * 11941631215446631813142717069078173019969173788956743057145850950934061460315779669838854206395652056332297173002416757579832144302408560673726279761 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) = N3.frac (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613) (26110726736049989729077597330511277442010971797225964810110393121498744324180782325308611465828716987306899006730481060185497463786341926924694696444590028743659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186529316219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12493939333 : Int) * (-12493939333 : Int) * (4780910450685127696455961 : Int) = (156098520056684484889 : Int) * 2186529316219 * 2186529316219 := rfl
  have hBridge37 : (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) = N3.frac (156098520056684484889) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P06LogY ^ 2) = (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogY) := pow_two q11EdgeS000G024082P06LogY
  have hBridge39 : (q11EdgeS000G024082P06LogY ^ 2) = N3.frac (156098520056684484889) (4780910450685127696455961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4780910450685127696455961 - (156098520056684484889 : Int) * 1) * (4780910450685127696455961 : Int) = (4780754352165071011971072 : Int) * 1 * 4780910450685127696455961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2)) = N3.frac (4780754352165071011971072) (4780910450685127696455961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26110726736049989729077597330511277442010971797225964810110393121498744324180782325308611465828716987306899006730481060185497463786341926924694696444590028743659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4780910450685127696455961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26109874211025071552952516092672403168027393423589658418947524497756125082452944459864691614751925423093113462370448662214529656128835268137615618037991937671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4780754352165071011971072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 4780910450685127696455961 * (26109874211025071552952516092672403168027393423589658418947524497756125082452944459864691614751925423093113462370448662214529656128835268137615618037991937671168 : Int) = (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 26110726736049989729077597330511277442010971797225964810110393121498744324180782325308611465828716987306899006730481060185497463786341926924694696444590028743659 * (4780754352165071011971072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))) = N3.frac (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613) (26109874211025071552952516092672403168027393423589658418947524497756125082452944459864691614751925423093113462370448662214529656128835268137615618037991937671168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26109874211025071552952516092672403168027393423589658418947524497756125082452944459864691614751925423093113462370448662214529656128835268137615618037991937671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * (13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 : Int) = (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 1 * 26109874211025071552952516092672403168027393423589658418947524497756125082452944459864691614751925423093113462370448662214529656128835268137615618037991937671168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2)))) = N3.frac (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613) (13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G024082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G024082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G024082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271754422111 : Int) * 1099511627776 - (1087017688443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087017688443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087017688443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087017688443 : Int) = (1 : Int) * 1099511627776 * (1087017688443 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) / q11EdgeS000G024082P06LogDown) = N3.frac (1) (1087017688443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-216267071771591238051198761993163542698426925876146486067483083470207216571872248811627901786104795428354202508168585065669944871784368248 : Int) * 13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 - (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835) * (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) = (-172319957433671764278615584355283633555274703414986601439542453521360202932719805959626971121058046973561915404502239643495871932669163229999812164764710735884991 : Int) * 18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 * 13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) = N3.frac (-172319957433671764278615584355283633555274703414986601439542453521360202932719805959626971121058046973561915404502239643495871932669163229999812164764710735884991) (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-172319957433671764278615584355283633555274703414986601439542453521360202932719805959626971121058046973561915404502239643495871932669163229999812164764710735884991 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) * (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Int) = (980307272046674433869171029261491903960267934869791548449871601790994874274404105029075087956869611567686498015180914569784734071853716098556740458565778824690967251083323645809 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogK : Rat) * L2.lo)) = N3.frac (980307272046674433869171029261491903960267934869791548449871601790994874274404105029075087956869611567686498015180914569784734071853716098556740458565778824690967251083323645809) (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-216267071771591238051198761993163542698426925876146486067483083470207216571872248811627901786104795428354202508168585065669944871784368248 : Int) * 13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 + (180755743752870462592460977472061069428272819234658966091334623170669424713932363695823116461510323321989878130391385562101185518613 : Int) * 18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835) * (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) = (-172319957433671764278615583937737865486143934826401743479081383142049990500657594288643991596811675884378155267150840617407025058872544748795711516310972187888961 : Int) * 18923941176820807882923330408251274575998485284700132699094826352597943392392744371078726852933122619243700024024285142378031547886667691835 * 13054937105512535776476258046336201584013696711794829209473762248878062541226472229932345807375962711546556731185224331107264828064417634068807809018995968835584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) = N3.frac (-172319957433671764278615583937737865486143934826401743479081383142049990500657594288643991596811675884378155267150840617407025058872544748795711516310972187888961) (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087017688443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-172319957433671764278615583937737865486143934826401743479081383142049990500657594288643991596811675884378155267150840617407025058872544748795711516310972187888961 : Int) * 1087017688443 + (1 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) * (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) = (-172319957419800368700439904260390929852421643139279864295154032680700019217507577178084225024187254324968702326383343767108363683505317157622677591899045791616321 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 * 1087017688443 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) / q11EdgeS000G024082P06LogDown)) = N3.frac (-172319957419800368700439904260390929852421643139279864295154032680700019217507577178084225024187254324968702326383343767108363683505317157622677591899045791616321) (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-172319957419800368700439904260390929852421643139279864295154032680700019217507577178084225024187254324968702326383343767108363683505317157622677591899045791616321 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520) * (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Int) = (980307272047997313240170759605478384913931106477688834862484921239731371338246346714846735251103636385550446120577007252453780595299110631218753078469349697152109125341073236111 : Int) * 15078452356866978821830078043518312829535819702123027736942195397454162235116575425571859407519236931836273024518934102428890876414402367349473019416940344005099520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) / q11EdgeS000G024082P06LogDown)) + ((q11EdgeS000G024082P06LogK : Rat) * L2.hi)) = N3.frac (980307272047997313240170759605478384913931106477688834862484921239731371338246346714846735251103636385550446120577007252453780595299110631218753078469349697152109125341073236111) (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749557917693 : Int) * 1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 ≤ (980307272046674433869171029261491903960267934869791548449871601790994874274404105029075087956869611567686498015180914569784734071853716098556740458565778824690967251083323645809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432465151632822381857942514320326339629284334302306507642686274433533905730929709644140965770109741093280418000914353446305095914439165205256648087510372866533281211684470390784 rfl
  have hInt115 : (980307272046674433869171029261491903960267934869791548449871601790994874274404105029075087956869611567686498015180914569784734071853716098556740458565778824690967251083323645809 : Int) * 1099511627776 < ((749557917693 : Int)+1) * 1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005528122757110138229307054954415103006806869589736390243799340100287413383428756081935103825154401118278212419668809093071246517049097672157389561352498685466718788315529609215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogK : Rat) * L2.lo))) = N3.frac (749557917693) 1099511627776 := root129_rdn_cert (749557917693 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749557917695 : Int)-1) * 1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 < (980307272047997313240170759605478384913931106477688834862484921239731371338246346714846735251103636385550446120577007252453780595299110631218753078469349697152109125341073236111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448993127802094380744329031345799541615165730556022054895145533065140335408157459030263542748417103551770862331937158190248243940691196478272196573378094787347045027233593819135 rfl
  have hInt119 : (980307272047997313240170759605478384913931106477688834862484921239731371338246346714846735251103636385550446120577007252453780595299110631218753078469349697152109125341073236111 : Int) * 1099511627776 ≤ (749557917695 : Int) * 1437993274389932520087249569274741442636091203892042897886485614533821319114358465726076069595264142211558630420583162539376342431488262877414037648862871552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 989000146587838139342920537928941901020925473336020842991340081468680983706201006695812526846847038659787768088646004349128098490797066399141841075484776764652954972766406180864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) / q11EdgeS000G024082P06LogDown)) + ((q11EdgeS000G024082P06LogK : Rat) * L2.hi))) = N3.frac (749557917695) 1099511627776 := root129_rup_cert (749557917695 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P06LogPositive.lo = N3.frac (749557917693) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G024082P06LogPositive.hi = N3.frac (749557917695) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749557917693 : Int) * 1099511627776 = (749557917693 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogK : Rat) * L2.lo))) = q11EdgeS000G024082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749557917695 : Int) * 1099511627776 = (749557917695 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P06LogY * q11EdgeS000G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P06LogY) * q11EdgeS000G024082P06LogP6) / ((1 : Rat) - (q11EdgeS000G024082P06LogY ^ 2))))) + ((q11EdgeS000G024082P06LogUp - q11EdgeS000G024082P06LogDown) / q11EdgeS000G024082P06LogDown)) + ((q11EdgeS000G024082P06LogK : Rat) * L2.hi))) = q11EdgeS000G024082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P06LogValue : QI := ⟨((749557917693 : Rat) / 1099511627776), ((749557917695 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P06LogValue_exact : logI q11EdgeS000G024082P06LogArgument = q11EdgeS000G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P06LogArgument q11EdgeS000G024082P06LogK q11EdgeS000G024082P06LogPositive q11EdgeS000G024082P06LogValue q11EdgeS000G024082P06LogK_exact q11EdgeS000G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06LogArgument = N3.frac (49466765721599057942704697473614022028955841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (49466765721599057942704697473614022028955841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49466765721599057942704697473614022028955840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P06LogPositive.lo = N3.frac (749557917693) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082P06LogPositive.hi = N3.frac (749557917695) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082P06LogValue.lo = N3.frac (749557917693) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082P06LogValue.hi = N3.frac (749557917695) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749557917693 : Int) * 1099511627776 = (749557917693 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082P06LogPositive.lo = q11EdgeS000G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749557917695 : Int) * 1099511627776 = (749557917695 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082P06LogPositive.hi = q11EdgeS000G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P06AtanMagnitude : Rat := ((7029968776833162458721 : Rat) / 215185311650000000000)
def q11EdgeS000G024082P06AtanReduced : Rat := ((215185311650000000000 : Rat) / 7029968776833162458721)
def q11EdgeS000G024082P06AtanRatio : Rat := ((215185311650000000000 : Rat) / 7029968776833162458721)
def q11EdgeS000G024082P06AtanDown : Rat := ((33655733019 : Rat) / 1099511627776)
def q11EdgeS000G024082P06AtanUp : Rat := ((8413933255 : Rat) / 274877906944)
def q11EdgeS000G024082P06AtanIndex : Nat := 0
theorem q11EdgeS000G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P06AtanArgument = q11EdgeS000G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P06AtanArgument = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (7029968776833162458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029968776833162458721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P06AtanMagnitude = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029968776833162458721 : Int) * 215185311650000000000 = (7029968776833162458721 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P06AtanArgument = q11EdgeS000G024082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P06AtanMagnitude = q11EdgeS000G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P06AtanMagnitude = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (7029968776833162458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6814783465183162458720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (7029968776833162458721 : Int) = (215185311650000000000 : Int) * 1 * (7029968776833162458721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P06AtanMagnitude) = N3.frac (215185311650000000000) (7029968776833162458721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P06AtanReduced = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hInt14 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 7029968776833162458721 = (215185311650000000000 : Int) * 7029968776833162458721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P06AtanMagnitude) = q11EdgeS000G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P06AtanIndex_exact : atIdx q11EdgeS000G024082P06AtanReduced = q11EdgeS000G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P06AtanReduced = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7029968776833162458721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029968776833162458720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 7029968776833162458721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5308486283633162458720 rfl
  have hBridge13 : q11EdgeS000G024082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P06AtanIndex]
theorem q11EdgeS000G024082P06AtanRatio_exact : (q11EdgeS000G024082P06AtanReduced - (q11EdgeS000G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P06AtanReduced * ((q11EdgeS000G024082P06AtanIndex : Rat) / 4)) = q11EdgeS000G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P06AtanReduced = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 7029968776833162458721) * (7029968776833162458721 : Int) = (215185311650000000000 : Int) * 7029968776833162458721 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P06AtanReduced - ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (7029968776833162458721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7029968776833162458721 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P06AtanReduced * ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P06AtanReduced * ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (7029968776833162458721 : Int) = (215185311650000000000 : Int) * 7029968776833162458721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P06AtanReduced - ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P06AtanReduced * ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (7029968776833162458721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P06AtanRatio = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hInt35 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7029968776833162458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 7029968776833162458721 = (215185311650000000000 : Int) * 7029968776833162458721 := rfl
  have hBridge38 : ((q11EdgeS000G024082P06AtanReduced - ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P06AtanReduced * ((q11EdgeS000G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P06AtanDown_exact : rdn q11EdgeS000G024082P06AtanRatio = q11EdgeS000G024082P06AtanDown := by
  have hBridge1 : q11EdgeS000G024082P06AtanRatio = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hInt2 : 0 < (7029968776833162458721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33655733019 : Int) * 7029968776833162458721 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774448374232415791301 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((33655733019 : Int)+1) * 7029968776833162458721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6255520402600746667419 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P06AtanRatio) = N3.frac (33655733019) 1099511627776 := root129_rdn_cert (33655733019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33655733019 : Int) * 1099511627776 = (33655733019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P06AtanRatio) = q11EdgeS000G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P06AtanUp_exact : rup q11EdgeS000G024082P06AtanRatio = q11EdgeS000G024082P06AtanUp := by
  have hBridge1 : q11EdgeS000G024082P06AtanRatio = N3.frac (215185311650000000000) (7029968776833162458721) := rfl
  have hInt2 : 0 < (7029968776833162458721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33655733020 : Int)-1) * 7029968776833162458721 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774448374232415791300 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (33655733020 : Int) * 7029968776833162458721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6255520402600746667420 rfl
  have hBridge5 : (rup q11EdgeS000G024082P06AtanRatio) = N3.frac (33655733020) 1099511627776 := root129_rup_cert (33655733020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P06AtanUp = N3.frac (8413933255) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33655733020 : Int) * 274877906944 = (8413933255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P06AtanRatio) = q11EdgeS000G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P06AtanH0 : Rat := ((993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G024082P06AtanH1 : Rat := ((821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G024082P06AtanH2 : Rat := ((135956240256923672851981895121436878652913415321173545351155653664258031877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082P06AtanH3 : Rat := ((16064811352957387922070696249528723204424384225175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082P06AtanH4 : Rat := ((13287989640475505060078687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P06AtanP1 : Rat := ((1132708365046206854361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P06AtanP2 : Rat := ((1283028240245651005912217932919938664718321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P06AtanP3 : Rat := ((1453296820316763248305514623215242404790296638808857267535447881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P06AtanP4 : Rat := ((1646161465267851955599909554647098461636747568963632908563873437108071418642273059041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P06AtanP5 : Rat := ((1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P06AtanP6 : Rat := ((2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P06AtanH6_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 6 0 = q11EdgeS000G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P06AtanH5_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 5 1 = q11EdgeS000G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1132708365046206854361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH6)) = q11EdgeS000G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 5 0 q11EdgeS000G024082P06AtanH6 q11EdgeS000G024082P06AtanH5 q11EdgeS000G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_03e9b67c4a36a25e : q11EdgeS000G024082P06AtanH4 = N3.frac (13287989640475505060078687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanH4_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 4 2 = q11EdgeS000G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH4 = N3.frac (13287989640475505060078687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03e9b67c4a36a25e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1132708365046206854361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1132708365046206854361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH5) = N3.frac (-1132708365046206854361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1132708365046206854361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287989640475505060078687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH5)) = N3.frac (13287989640475505060078687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287989640475505060078687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287989640475505060078687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH5)) = q11EdgeS000G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 4 1 q11EdgeS000G024082P06AtanH5 q11EdgeS000G024082P06AtanH4 q11EdgeS000G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71c880ae239f2939 : q11EdgeS000G024082P06AtanH3 = N3.frac (16064811352957387922070696249528723204424384225175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanH3_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 3 3 = q11EdgeS000G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH3 = N3.frac (16064811352957387922070696249528723204424384225175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71c880ae239f2939
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH4 = N3.frac (13287989640475505060078687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03e9b67c4a36a25e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1132708365046206854361 : Int) * (13287989640475505060078687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1672379668934882595690987192912858827267678223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH4) = N3.frac (-1672379668934882595690987192912858827267678223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1672379668934882595690987192912858827267678223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064811352957387922070696249528723204424384225175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH4)) = N3.frac (16064811352957387922070696249528723204424384225175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064811352957387922070696249528723204424384225175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064811352957387922070696249528723204424384225175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH4)) = q11EdgeS000G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 3 2 q11EdgeS000G024082P06AtanH4 q11EdgeS000G024082P06AtanH3 q11EdgeS000G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c258e04aeee81d03 : q11EdgeS000G024082P06AtanH2 = N3.frac (135956240256923672851981895121436878652913415321173545351155653664258031877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanH2_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 2 4 = q11EdgeS000G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH2 = N3.frac (135956240256923672851981895121436878652913415321173545351155653664258031877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c258e04aeee81d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH3 = N3.frac (16064811352957387922070696249528723204424384225175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71c880ae239f2939
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1132708365046206854361 : Int) * (16064811352957387922070696249528723204424384225175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18196746202384105186402487153569413160568947649822884841604767054738175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH3) = N3.frac (-18196746202384105186402487153569413160568947649822884841604767054738175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18196746202384105186402487153569413160568947649822884841604767054738175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135956240256923672851981895121436878652913415321173545351155653664258031877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH3)) = N3.frac (135956240256923672851981895121436878652913415321173545351155653664258031877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135956240256923672851981895121436878652913415321173545351155653664258031877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135956240256923672851981895121436878652913415321173545351155653664258031877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH3)) = q11EdgeS000G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 2 3 q11EdgeS000G024082P06AtanH3 q11EdgeS000G024082P06AtanH2 q11EdgeS000G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2962d10933fccad6 : q11EdgeS000G024082P06AtanH1 = N3.frac (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanH1_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 1 5 = q11EdgeS000G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH1 = N3.frac (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2962d10933fccad6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH2 = N3.frac (135956240256923672851981895121436878652913415321173545351155653664258031877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c258e04aeee81d03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1132708365046206854361 : Int) * (135956240256923672851981895121436878652913415321173545351155653664258031877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-153998770619249303598984096805968980207729967415982036486049443372194852117420677975065034465597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH2) = N3.frac (-153998770619249303598984096805968980207729967415982036486049443372194852117420677975065034465597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-153998770619249303598984096805968980207729967415982036486049443372194852117420677975065034465597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH2)) = N3.frac (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH2)) = q11EdgeS000G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 1 4 q11EdgeS000G024082P06AtanH2 q11EdgeS000G024082P06AtanH1 q11EdgeS000G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a701d671968f5871 : q11EdgeS000G024082P06AtanH0 = N3.frac (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanH0_exact : hsum (-q11EdgeS000G024082P06AtanDown ^ 2) 0 6 = q11EdgeS000G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge8 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (-1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P06AtanH0 = N3.frac (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a701d671968f5871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P06AtanH1 = N3.frac (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2962d10933fccad6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1132708365046206854361 : Int) * (821893012517692633811286404584859657181418051205063370320152870681438009869194349724915208367184969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-310321696817272415848884838450108500431712160668993260521406229465929065882207422897407483137123887778220723158043766603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH1) = N3.frac (-310321696817272415848884838450108500431712160668993260521406229465929065882207422897407483137123887778220723158043766603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-310321696817272415848884838450108500431712160668993260521406229465929065882207422897407483137123887778220723158043766603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH1)) = N3.frac (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P06AtanDown ^ 2)) * q11EdgeS000G024082P06AtanH1)) = q11EdgeS000G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P06AtanDown ^ 2) 0 5 q11EdgeS000G024082P06AtanH1 q11EdgeS000G024082P06AtanH0 q11EdgeS000G024082P06AtanH1_exact hBridge33
theorem q11EdgeS000G024082P06AtanP0_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e267297093c985f : q11EdgeS000G024082P06AtanP1 = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP1_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP1 = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e267297093c985f
  have hBridge2 : q11EdgeS000G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP0 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1132708365046206854361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1132708365046206854361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP0 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 0 q11EdgeS000G024082P06AtanP0 q11EdgeS000G024082P06AtanP1 q11EdgeS000G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19fde59487f30c15 : q11EdgeS000G024082P06AtanP2 = N3.frac (1283028240245651005912217932919938664718321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP2_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP2 = N3.frac (1283028240245651005912217932919938664718321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19fde59487f30c15
  have hBridge2 : q11EdgeS000G024082P06AtanP1 = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e267297093c985f
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1132708365046206854361 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1283028240245651005912217932919938664718321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP1 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (1283028240245651005912217932919938664718321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1283028240245651005912217932919938664718321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1283028240245651005912217932919938664718321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP1 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 1 q11EdgeS000G024082P06AtanP1 q11EdgeS000G024082P06AtanP2 q11EdgeS000G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf99145e6c116913 : q11EdgeS000G024082P06AtanP3 = N3.frac (1453296820316763248305514623215242404790296638808857267535447881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP3_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP3 = N3.frac (1453296820316763248305514623215242404790296638808857267535447881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf99145e6c116913
  have hBridge2 : q11EdgeS000G024082P06AtanP2 = N3.frac (1283028240245651005912217932919938664718321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19fde59487f30c15
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1283028240245651005912217932919938664718321 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1453296820316763248305514623215242404790296638808857267535447881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP2 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (1453296820316763248305514623215242404790296638808857267535447881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453296820316763248305514623215242404790296638808857267535447881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1453296820316763248305514623215242404790296638808857267535447881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP2 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 2 q11EdgeS000G024082P06AtanP2 q11EdgeS000G024082P06AtanP3 q11EdgeS000G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d98c396aca8998f1 : q11EdgeS000G024082P06AtanP4 = N3.frac (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP4_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP4 = N3.frac (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d98c396aca8998f1
  have hBridge2 : q11EdgeS000G024082P06AtanP3 = N3.frac (1453296820316763248305514623215242404790296638808857267535447881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf99145e6c116913
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453296820316763248305514623215242404790296638808857267535447881 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP3 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP3 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 3 q11EdgeS000G024082P06AtanP3 q11EdgeS000G024082P06AtanP4 q11EdgeS000G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_312b818cc45975bb : q11EdgeS000G024082P06AtanP5 = N3.frac (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP5_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP5 = N3.frac (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_312b818cc45975bb
  have hBridge2 : q11EdgeS000G024082P06AtanP4 = N3.frac (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d98c396aca8998f1
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1646161465267851955599909554647098461636747568963632908563873437108071418642273059041 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP4 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP4 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 4 q11EdgeS000G024082P06AtanP4 q11EdgeS000G024082P06AtanP5 q11EdgeS000G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_723671c127c44655 : q11EdgeS000G024082P06AtanP6 = N3.frac (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanP6_exact : (q11EdgeS000G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P06AtanP6 = N3.frac (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_723671c127c44655
  have hBridge2 : q11EdgeS000G024082P06AtanP5 = N3.frac (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_312b818cc45975bb
  have hBridge3 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33655733019 : Int) * (33655733019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1132708365046206854361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P06AtanDown ^ 2) = (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanDown) := pow_two q11EdgeS000G024082P06AtanDown
  have hBridge10 : (q11EdgeS000G024082P06AtanDown ^ 2) = N3.frac (1132708365046206854361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1864620861925616818769948140959907109650926412126597716924402968525091634488008785648669749562101441327801 : Int) * (1132708365046206854361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P06AtanP5 * (q11EdgeS000G024082P06AtanDown ^ 2)) = N3.frac (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P06AtanP5 * (q11EdgeS000G024082P06AtanDown ^ 2)) = q11EdgeS000G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P06AtanDown ^ 2) 5 q11EdgeS000G024082P06AtanP5 q11EdgeS000G024082P06AtanP6 q11EdgeS000G024082P06AtanP5_exact hBridge19
def q11EdgeS000G024082P06AtanSeries : QI := ⟨((525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Rat) / (5005 * 2 ^ 520)), ((525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G024082P06AtanShifted : QI := ⟨((525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Rat) / (5005 * 2 ^ 520)), ((525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G024082P06AtanPositive : QI := ⟨((504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082P06AtanValue : QI := ⟨((1693463598549 : Rat) / 1099511627776), ((1693463598551 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7018f900ef03840a : q11EdgeS000G024082P06AtanSeries.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba244bb3f227b528 : q11EdgeS000G024082P06AtanSeries.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanSeries_exact : atser q11EdgeS000G024082P06AtanRatio = q11EdgeS000G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P06AtanRatio q11EdgeS000G024082P06AtanDown q11EdgeS000G024082P06AtanUp q11EdgeS000G024082P06AtanH0 q11EdgeS000G024082P06AtanP6 q11EdgeS000G024082P06AtanSeries
    q11EdgeS000G024082P06AtanDown_exact q11EdgeS000G024082P06AtanUp_exact q11EdgeS000G024082P06AtanH0_exact q11EdgeS000G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06AtanDown = N3.frac (33655733019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P06AtanUp = N3.frac (8413933255) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G024082P06AtanH0 = N3.frac (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a701d671968f5871
  have hBridge7 : q11EdgeS000G024082P06AtanP6 = N3.frac (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_723671c127c44655
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33655733019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33655733019 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33655733019 : Int) * (993855881366642534601679996382709463116505018078582059179282446038683405410601652509516053529715941215044500486349741183157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (33448948202638657996963611467129355438493920580826526145821188259871202838764949289020483654490632300441836174572802543120081171560983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) = N3.frac (33448948202638657996963611467129355438493920580826526145821188259871202838764949289020483654490632300441836174572802543120081171560983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33655733019 : Int) * (2112071647942814443010888536241481037637433703570963487224035280079563999589605019826707043210803939601959264579906887267390161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) = N3.frac (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat)) = N3.frac (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33448948202638657996963611467129355438493920580826526145821188259871202838764949289020483654490632300441836174572802543120081171560983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) - ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat))) = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33448948202638657996963611467129355438493920580826526145821188259871202838764949289020483654490632300441836174572802543120081171560983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (71083319500162723473431655085710991515876559247696734046609348826194695048111572114949853892229713927596942138014929389750613723523426059 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (525684862574588821139395370190979915027686408333486418282251371301353000503131392219609896888571475693493506146002930285923874937577216943152981556798298535819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) + ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat))) = N3.frac (525684862574588821139395370190979915027686408333486418282251371301353000503131392219609896888571475693493506146002930285923874937577216943152981556798298535819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8413933255 : Int) * 1099511627776 - (33655733019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P06AtanUp - q11EdgeS000G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((525684862574588821139395370190979915027686408333486418282251371301353000503131392219609896888571475693493506146002930285923874937577216943152981556798298535819 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) + ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P06AtanUp - q11EdgeS000G024082P06AtanDown)) = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P06AtanSeries.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7018f900ef03840a
  have hBridge52 : q11EdgeS000G024082P06AtanSeries.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba244bb3f227b528
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) - ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat))) = q11EdgeS000G024082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanH0) + ((q11EdgeS000G024082P06AtanDown * q11EdgeS000G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P06AtanUp - q11EdgeS000G024082P06AtanDown)) = q11EdgeS000G024082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4db831f6f4fceef : q11EdgeS000G024082P06AtanShifted.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df6a3fee1b610a0e : q11EdgeS000G024082P06AtanShifted.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanShifted_exact : atanS q11EdgeS000G024082P06AtanReduced = q11EdgeS000G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P06AtanReduced q11EdgeS000G024082P06AtanRatio q11EdgeS000G024082P06AtanIndex q11EdgeS000G024082P06AtanSeries q11EdgeS000G024082P06AtanShifted
    q11EdgeS000G024082P06AtanIndex_exact q11EdgeS000G024082P06AtanRatio_exact q11EdgeS000G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06AtanSeries.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7018f900ef03840a
  have hBridge5 : q11EdgeS000G024082P06AtanSeries.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba244bb3f227b528
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P06AtanSeries.lo) = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P06AtanSeries.hi) = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P06AtanShifted.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4db831f6f4fceef
  have hBridge17 : q11EdgeS000G024082P06AtanShifted.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6a3fee1b610a0e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P06AtanSeries.lo) = q11EdgeS000G024082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P06AtanSeries.hi) = q11EdgeS000G024082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ad79a56105c6337 : q11EdgeS000G024082P06AtanPositive.lo = N3.frac (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b53fb6e250c5cbe : q11EdgeS000G024082P06AtanPositive.hi = N3.frac (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P06AtanPositive_exact : atanP q11EdgeS000G024082P06AtanMagnitude = q11EdgeS000G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P06AtanMagnitude q11EdgeS000G024082P06AtanReduced q11EdgeS000G024082P06AtanShifted q11EdgeS000G024082P06AtanPositive
    q11EdgeS000G024082P06AtanReduced_exact q11EdgeS000G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06AtanMagnitude = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (7029968776833162458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6814783465183162458720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P06AtanShifted.lo = N3.frac (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4db831f6f4fceef
  have hBridge24 : q11EdgeS000G024082P06AtanShifted.hi = N3.frac (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6a3fee1b610a0e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (525684862590213172633726911309044809162801205693758151986289551911403081086056377772402823817273607739326283461657864076186515085168934061427819424756280866699 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P06AtanShifted.hi) = N3.frac (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (525684862574588821084661214175854617953144033917488954815026420680626515287242193623439981701525565164982118648986050561674229491305721313045008989685260470389 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P06AtanShifted.lo) = N3.frac (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P06AtanPositive.lo = N3.frac (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ad79a56105c6337
  have hBridge46 : q11EdgeS000G024082P06AtanPositive.hi = N3.frac (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b53fb6e250c5cbe
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P06AtanShifted.hi) = q11EdgeS000G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P06AtanShifted.lo) = q11EdgeS000G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P06AtanValue_exact : atanI q11EdgeS000G024082P06AtanArgument = q11EdgeS000G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P06AtanArgument q11EdgeS000G024082P06AtanMagnitude q11EdgeS000G024082P06AtanPositive q11EdgeS000G024082P06AtanValue
    q11EdgeS000G024082P06AtanMagnitude_exact q11EdgeS000G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06AtanArgument = N3.frac (7029968776833162458721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (7029968776833162458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029968776833162458721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P06AtanPositive.lo = N3.frac (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ad79a56105c6337
  have hBridge10 : q11EdgeS000G024082P06AtanPositive.hi = N3.frac (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b53fb6e250c5cbe
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1693463598549 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102031014469980948198056887617423367029766369656319318384438908010231674674657924928859328613622162780802421714732072944875643019996849316776333776996694008901416527748661248 rfl
  have hInt13 : (504670534259605453776740632200335348428656596229915650379945514345228479853501361848843024545877474308164384299003446974346005042462921164159016234587934089028458980836968673 : Int) * 1099511627776 < ((1693463598549 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225635385380422852990263401035019308107119499152591467042838557936191318345449998014956007628200843350001335366436690163147004360246278527861851834699843591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P06AtanPositive.lo) = N3.frac (1693463598549) 1099511627776 := root129_rdn_cert (1693463598549 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1693463598551 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102031017419204479087473189399469881419812630999923440994104227138498852091986991973160125456253186618239754392256330031929005464051387896058671422402257087319828135344603135 rfl
  have hInt17 : (504670534259903464634035887438974692553800948294520888909195600946940128312628070989277708368471377161682444836655429541821623513420660364456797212026240418794061713094670111 : Int) * 1099511627776 ≤ (1693463598551 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225635382431199322100847099252972793717073237808987344433173238807924140928120930970655210785569819512564002688912433076093641916191739948579514189294280512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082P06AtanPositive.hi) = N3.frac (1693463598551) 1099511627776 := root129_rup_cert (1693463598551 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P06AtanValue.lo = N3.frac (1693463598549) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082P06AtanValue.hi = N3.frac (1693463598551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693463598549 : Int) * 1099511627776 = (1693463598549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P06AtanPositive.lo) = q11EdgeS000G024082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693463598551 : Int) * 1099511627776 = (1693463598551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P06AtanPositive.hi) = q11EdgeS000G024082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P06 : EV := ⟨⟨((-236438468263 : Rat) / 274877906944), ((-472876936525 : Rat) / 549755813888)⟩, ⟨((749557917693 : Rat) / 2199023255552), ((749557917695 : Rat) / 2199023255552)⟩, ⟨((1693463598549 : Rat) / 1099511627776), ((1693463598551 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082P06AtU_exact : edge q11EdgeS000G024082P06U q11EdgeS000G024082Y = q11EdgeS000G024082P06 := by
  refine q11Edge082_exact q11EdgeS000G024082P06U q11EdgeS000G024082Y q11EdgeS000G024082P06LogArgument q11EdgeS000G024082P06AtanArgument q11EdgeS000G024082P06LogValue q11EdgeS000G024082P06AtanValue q11EdgeS000G024082P06
    q11EdgeS000G024082P06LogArgument_exact q11EdgeS000G024082P06AtanArgument_exact q11EdgeS000G024082P06LogValue_exact q11EdgeS000G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P06U = N3.frac (7029968776833162458721) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (7029968776833162458721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029968776833162458721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P06LogValue.lo = N3.frac (749557917693) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082P06LogValue.hi = N3.frac (749557917695) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749557917693 : Int) * (2199023255552 : Int) = (749557917693 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) = N3.frac (749557917693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749557917695 : Int) * (2199023255552 : Int) = (749557917695 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) = N3.frac (749557917695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P06AtanValue.lo = N3.frac (1693463598549) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082P06AtanValue.hi = N3.frac (1693463598551) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749557917693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449465337859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449465337859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7029968776833162458721 : Int) * (-1449465337859 : Int) * (10998999695410053671768073175040000 : Int) = (-10189696068250700795305469406018339 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189696068250700795305469406018339) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1693463598549 : Int) * (505468736002300260651106304 : Int) = (33493427593905979117265625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.lo) = N3.frac (33493427593905979117265625) (505468736002300260651106304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189696068250700795305469406018339 : Int) * 505468736002300260651106304 + (33493427593905979117265625 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (-9460879083807306689713769406018339 : Int) * 10998999695410053671768073175040000 * 505468736002300260651106304 := rfl
  have hBridge57 : ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.lo)) = N3.frac (-9460879083807306689713769406018339) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749557917695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449465337857 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449465337857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7029968776833162458721 : Int) * (-1449465337857 : Int) * (10998999695410053671768073175040000 : Int) = (-10189696068236640857751803081100897 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189696068236640857751803081100897) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1693463598551 : Int) * (8592968512039104431068807168 : Int) = (569388269097074099092421875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.hi) = N3.frac (569388269097074099092421875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189696068236640857751803081100897 : Int) * 8592968512039104431068807168 + (569388269097074099092421875 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (-9460879083792386010913503081100897 : Int) * 10998999695410053671768073175040000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.hi)) = N3.frac (-9460879083792386010913503081100897) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-945753873052 : Int) * 10998999695410053671768073175040000 ≤ (-9460879083807306689713769406018339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2943265444207998841494170224295936 rfl
  have hInt80 : (-9460879083807306689713769406018339 : Int) * 1099511627776 < ((-945753873052 : Int)+1) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8055734251202054830273902950744063 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.lo))) = N3.frac (-945753873052) 1099511627776 := root129_rdn_cert (-945753873052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-945753873050 : Int)-1) * 10998999695410053671768073175040000 < (-9460879083792386010913503081100897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8349725584001626862020059283324927 rfl
  have hInt84 : (-9460879083792386010913503081100897 : Int) * 1099511627776 ≤ (-945753873050 : Int) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2649274111408426809748013891715072 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.hi))) = N3.frac (-945753873050) 1099511627776 := root129_rup_cert (-945753873050 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P06.g.lo = N3.frac (-236438468263) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-945753873052 : Int) * 274877906944 = (-236438468263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.lo))) = q11EdgeS000G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P06.g.hi = N3.frac (-472876936525) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-945753873050 : Int) * 549755813888 = (-472876936525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P06AtanValue.hi))) = q11EdgeS000G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P06.l.lo = N3.frac (749557917693) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749557917693 : Int) * 2199023255552 = (749557917693 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.lo) = q11EdgeS000G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P06.l.hi = N3.frac (749557917695) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749557917695 : Int) * 2199023255552 = (749557917695 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P06LogValue.hi) = q11EdgeS000G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P06.a.lo = N3.frac (1693463598549) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693463598549 : Int) * 1099511627776 = (1693463598549 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082P06AtanValue.lo = q11EdgeS000G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P06.a.hi = N3.frac (1693463598551) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693463598551 : Int) * 1099511627776 = (1693463598551 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082P06AtanValue.hi = q11EdgeS000G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P06_exact : edge (q11EdgeS000G024082X - pinnedEdge 6) q11EdgeS000G024082Y = q11EdgeS000G024082P06 := by
  rw [q11EdgeS000G024082P06U_exact]
  exact q11EdgeS000G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
