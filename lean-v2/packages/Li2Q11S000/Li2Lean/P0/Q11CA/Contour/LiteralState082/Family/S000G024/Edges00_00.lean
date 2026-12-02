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
def q11EdgeS000G024082P00U : Rat := ((10781293257249723192471 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082P00LogArgument : Rat := ((116282589017168253616993072608951908111085841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082P00AtanArgument : Rat := ((10781293257249723192471 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082P00U_exact : q11EdgeS000G024082X - pinnedEdge 0 = q11EdgeS000G024082P00U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (8 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (10781293257249723192471 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 0) = N3.frac (10781293257249723192471) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P00U = N3.frac (10781293257249723192471) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781293257249723192471 : Int) * 5001765973888747645000 = (10781293257249723192471 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 0) = q11EdgeS000G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P00LogArgument_exact : q11EdgeS000G024082P00U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P00LogArgument := by
  have hBridge1 : q11EdgeS000G024082P00U = N3.frac (10781293257249723192471) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781293257249723192471 : Int) * (10781293257249723192471 : Int) * (25017662857551252188479639546493046025000000 : Int) = (116236284298818345991270572608951908111085841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082P00U * q11EdgeS000G024082P00U) = N3.frac (116236284298818345991270572608951908111085841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00U ^ 2) = (q11EdgeS000G024082P00U * q11EdgeS000G024082P00U) := pow_two q11EdgeS000G024082P00U
  have hBridge8 : (q11EdgeS000G024082P00U ^ 2) = N3.frac (116236284298818345991270572608951908111085841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116236284298818345991270572608951908111085841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P00U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P00LogArgument = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 = (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P00U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P00AtanArgument_exact : q11EdgeS000G024082P00U / q11EdgeS000G024082Y = q11EdgeS000G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P00U = N3.frac (10781293257249723192471) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781293257249723192471 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (10781293257249723192471 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P00U / q11EdgeS000G024082Y) = N3.frac (10781293257249723192471) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P00AtanArgument = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781293257249723192471 : Int) * 215185311650000000000 = (10781293257249723192471 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P00U / q11EdgeS000G024082Y) = q11EdgeS000G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P00LogK : Int := 2
def q11EdgeS000G024082P00LogDown : Rat := ((319409479465 : Rat) / 274877906944)
def q11EdgeS000G024082P00LogUp : Rat := ((1277637917861 : Rat) / 1099511627776)
def q11EdgeS000G024082P00LogY : Rat := ((44531572521 : Rat) / 594287386409)
theorem q11EdgeS000G024082P00LogK_exact : logRed q11EdgeS000G024082P00LogArgument = q11EdgeS000G024082P00LogK := by
  have hBridge1 : q11EdgeS000G024082P00LogArgument = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7659880442266213991059135170716741406675761 : Int) * 116282589017168253616993072608951908111085841 + (-35603274952593657337349372941049148293879437 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P00LogArgument.num = (116282589017168253616993072608951908111085841 : Int) ∧ q11EdgeS000G024082P00LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (7659880442266213991059135170716741406675761) (-35603274952593657337349372941049148293879437) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116282589017168253616993072608951908111085841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116282589017168253616993072608951908111085841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116282589017168253616993072608951908111085841 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116282589017168253616993072608951908111085841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P00LogArgument / pow2z (2 : Int)) = N3.frac (116282589017168253616993072608951908111085841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116282589017168253616993072608951908111085841 : Int) * 3 ≤ (4 : Int) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51434838669315274164695014917033012066742477 rfl
  have hBridge42 : (q11EdgeS000G024082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100070651430205008753918558185972184100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100070651430205008753918558185972184099999999 rfl
  have hInt45 : (2 : Int) * 100070651430205008753918558185972184100000000 ≤ (116282589017168253616993072608951908111085841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148706464191094743343142101454911356133257523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116282589017168253616993072608951908111085841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G024082P00LogDown_exact : rdn (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK) = q11EdgeS000G024082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogArgument = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116282589017168253616993072608951908111085841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK) = N3.frac (116282589017168253616993072608951908111085841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277637917860 : Int) * 100070651430205008753918558185972184100000000 ≤ (116282589017168253616993072608951908111085841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93328047191673122045711643120572442775919616 rfl
  have hInt18 : (116282589017168253616993072608951908111085841 : Int) * 1099511627776 < ((1277637917860 : Int)+1) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6742604238531886708206915065399741324080383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK)) = N3.frac (1277637917860) 1099511627776 := root129_rdn_cert (1277637917860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P00LogDown = N3.frac (319409479465) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277637917860 : Int) * 274877906944 = (319409479465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK)) = q11EdgeS000G024082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P00LogUp_exact : rup (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK) = q11EdgeS000G024082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogArgument = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116282589017168253616993072608951908111085841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (116282589017168253616993072608951908111085841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK) = N3.frac (116282589017168253616993072608951908111085841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277637917861 : Int)-1) * 100070651430205008753918558185972184100000000 < (116282589017168253616993072608951908111085841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93328047191673122045711643120572442775919615 rfl
  have hInt18 : (116282589017168253616993072608951908111085841 : Int) * 1099511627776 ≤ (1277637917861 : Int) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6742604238531886708206915065399741324080384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK)) = N3.frac (1277637917861) 1099511627776 := root129_rup_cert (1277637917861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P00LogUp = N3.frac (1277637917861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277637917861 : Int) * 1099511627776 = (1277637917861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P00LogArgument / pow2z q11EdgeS000G024082P00LogK)) = q11EdgeS000G024082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P00LogY_exact : logCoordinate q11EdgeS000G024082P00LogDown = q11EdgeS000G024082P00LogY := by
  have hBridge1 : q11EdgeS000G024082P00LogDown = N3.frac (319409479465) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319409479465 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44531572521 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P00LogDown - (1 : Rat)) = N3.frac (44531572521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319409479465 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594287386409 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P00LogDown + (1 : Rat)) = N3.frac (594287386409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44531572521 : Int) * 274877906944 * (594287386409 : Int) = (44531572521 : Int) * 274877906944 * (594287386409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P00LogDown - (1 : Rat)) / (q11EdgeS000G024082P00LogDown + (1 : Rat))) = N3.frac (44531572521) (594287386409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P00LogDown = ((q11EdgeS000G024082P00LogDown - (1 : Rat)) / (q11EdgeS000G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P00LogDown = N3.frac (44531572521) (594287386409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt23 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44531572521 : Int) * 594287386409 = (44531572521 : Int) * 594287386409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P00LogDown = q11EdgeS000G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P00LogH0 : Rat := ((2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252 : Rat) / 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385)
def q11EdgeS000G024082P00LogH1 : Rat := ((6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761 : Rat) / 17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755)
def q11EdgeS000G024082P00LogH2 : Rat := ((3405773266879766438260414799824418869939458971814517330293599561095702112 : Rat) / 16960545056032698834231805736608419623997784526563042890622265537911220785)
def q11EdgeS000G024082P00LogH3 : Rat := ((1378097396855679436998086086086083202873368880151 : Rat) / 9604544552885668446262245839880674657068024789997)
def q11EdgeS000G024082P00LogH4 : Rat := ((3902800022653978597727060 : Rat) / 34964572266839167713612819)
def q11EdgeS000G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P00LogP1 : Rat := ((1983060951193082295441 : Rat) / 353177497644840077915281)
def q11EdgeS000G024082P00LogP2 : Rat := ((3932530736146812321874265621594765609384481 : Rat) / 124734344842671018782626569349099670871013308961)
def q11EdgeS000G024082P00LogP3 : Rat := ((7798448142219329780062011320668828167571753459471751762602451121 : Rat) / 44053363781903113855147547367814076945448790978085825689927962436133041)
def q11EdgeS000G024082P00LogP4 : Rat := ((15464797990739389632409703226553235163158494046047943965010481548561895033375683639361 : Rat) / 15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521)
def q11EdgeS000G024082P00LogP5 : Rat := ((30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201 : Rat) / 5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401)
def q11EdgeS000G024082P00LogP6 : Rat := ((60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641 : Rat) / 1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681)
theorem q11EdgeS000G024082P00LogH6_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 6 0 = q11EdgeS000G024082P00LogH6 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P00LogH5_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 5 1 = q11EdgeS000G024082P00LogH5 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353177497644840077915281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH6)) = q11EdgeS000G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 5 0 q11EdgeS000G024082P00LogH6 q11EdgeS000G024082P00LogH5 q11EdgeS000G024082P00LogH6_exact hBridge32
theorem q11EdgeS000G024082P00LogH4_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 4 2 = q11EdgeS000G024082P00LogH4 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH4 = N3.frac (3902800022653978597727060) (34964572266839167713612819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3884952474093240857068091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (1 : Int) * (3884952474093240857068091 : Int) = (1983060951193082295441 : Int) * 353177497644840077915281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH5) = N3.frac (1983060951193082295441) (3884952474093240857068091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3884952474093240857068091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34964572266839167713612819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3884952474093240857068091 + (1983060951193082295441 : Int) * 9) * (34964572266839167713612819 : Int) = (3902800022653978597727060 : Int) * 9 * 3884952474093240857068091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH5)) = N3.frac (3902800022653978597727060) (34964572266839167713612819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34964572266839167713612819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34964572266839167713612819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3902800022653978597727060 : Int) * 34964572266839167713612819 = (3902800022653978597727060 : Int) * 34964572266839167713612819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH5)) = q11EdgeS000G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 4 1 q11EdgeS000G024082P00LogH5 q11EdgeS000G024082P00LogH4 q11EdgeS000G024082P00LogH5_exact hBridge32
theorem q11EdgeS000G024082P00LogH3_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 3 3 = q11EdgeS000G024082P00LogH3 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH3 = N3.frac (1378097396855679436998086086086083202873368880151) (9604544552885668446262245839880674657068024789997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH4 = N3.frac (3902800022653978597727060) (34964572266839167713612819) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34964572266839167713612819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1372077793269381206608892262840096379581146398571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (3902800022653978597727060 : Int) * (1372077793269381206608892262840096379581146398571 : Int) = (859943369471175769884831892283831898888925940 : Int) * 353177497644840077915281 * 34964572266839167713612819 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH4) = N3.frac (859943369471175769884831892283831898888925940) (1372077793269381206608892262840096379581146398571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372077793269381206608892262840096379581146398571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9604544552885668446262245839880674657068024789997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1372077793269381206608892262840096379581146398571 + (859943369471175769884831892283831898888925940 : Int) * 7) * (9604544552885668446262245839880674657068024789997 : Int) = (1378097396855679436998086086086083202873368880151 : Int) * 7 * 1372077793269381206608892262840096379581146398571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH4)) = N3.frac (1378097396855679436998086086086083202873368880151) (9604544552885668446262245839880674657068024789997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9604544552885668446262245839880674657068024789997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9604544552885668446262245839880674657068024789997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1378097396855679436998086086086083202873368880151 : Int) * 9604544552885668446262245839880674657068024789997 = (1378097396855679436998086086086083202873368880151 : Int) * 9604544552885668446262245839880674657068024789997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH4)) = q11EdgeS000G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 3 2 q11EdgeS000G024082P00LogH4 q11EdgeS000G024082P00LogH3 q11EdgeS000G024082P00LogH4_exact hBridge32
theorem q11EdgeS000G024082P00LogH2_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 2 4 = q11EdgeS000G024082P00LogH2 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH2 = N3.frac (3405773266879766438260414799824418869939458971814517330293599561095702112) (16960545056032698834231805736608419623997784526563042890622265537911220785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH3 = N3.frac (1378097396855679436998086086086083202873368880151) (9604544552885668446262245839880674657068024789997) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9604544552885668446262245839880674657068024789997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3392109011206539766846361147321683924799556905312608578124453107582244157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (1378097396855679436998086086086083202873368880151 : Int) * (3392109011206539766846361147321683924799556905312608578124453107582244157 : Int) = (2732851134645334282810730500546989027980413300381750433829290702691591 : Int) * 353177497644840077915281 * 9604544552885668446262245839880674657068024789997 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH3) = N3.frac (2732851134645334282810730500546989027980413300381750433829290702691591) (3392109011206539766846361147321683924799556905312608578124453107582244157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3392109011206539766846361147321683924799556905312608578124453107582244157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16960545056032698834231805736608419623997784526563042890622265537911220785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3392109011206539766846361147321683924799556905312608578124453107582244157 + (2732851134645334282810730500546989027980413300381750433829290702691591 : Int) * 5) * (16960545056032698834231805736608419623997784526563042890622265537911220785 : Int) = (3405773266879766438260414799824418869939458971814517330293599561095702112 : Int) * 5 * 3392109011206539766846361147321683924799556905312608578124453107582244157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH3)) = N3.frac (3405773266879766438260414799824418869939458971814517330293599561095702112) (16960545056032698834231805736608419623997784526563042890622265537911220785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16960545056032698834231805736608419623997784526563042890622265537911220785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16960545056032698834231805736608419623997784526563042890622265537911220785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3405773266879766438260414799824418869939458971814517330293599561095702112 : Int) * 16960545056032698834231805736608419623997784526563042890622265537911220785 = (3405773266879766438260414799824418869939458971814517330293599561095702112 : Int) * 16960545056032698834231805736608419623997784526563042890622265537911220785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH3)) = q11EdgeS000G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 2 3 q11EdgeS000G024082P00LogH3 q11EdgeS000G024082P00LogH2 q11EdgeS000G024082P00LogH3_exact hBridge32
theorem q11EdgeS000G024082P00LogH1_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 1 5 = q11EdgeS000G024082P00LogH1 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH1 = N3.frac (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761) (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH2 = N3.frac (3405773266879766438260414799824418869939458971814517330293599561095702112) (16960545056032698834231805736608419623997784526563042890622265537911220785) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16960545056032698834231805736608419623997784526563042890622265537911220785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (3405773266879766438260414799824418869939458971814517330293599561095702112 : Int) * (5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585 : Int) = (6753855974166560955835319762251560413719396140243764903597595381860189001962256796864511671392 : Int) * 353177497644840077915281 * 16960545056032698834231805736608419623997784526563042890622265537911220785 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH2) = N3.frac (6753855974166560955835319762251560413719396140243764903597595381860189001962256796864511671392) (5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585 + (6753855974166560955835319762251560413719396140243764903597595381860189001962256796864511671392 : Int) * 3) * (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 : Int) = (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761 : Int) * 3 * 5990082861582192519846566538060115380667355088232598844624253857349156312413430998968320516315585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH2)) = N3.frac (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761) (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761 : Int) * 17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 = (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761 : Int) * 17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH2)) = q11EdgeS000G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 1 4 q11EdgeS000G024082P00LogH2 q11EdgeS000G024082P00LogH1 q11EdgeS000G024082P00LogH2_exact hBridge32
theorem q11EdgeS000G024082P00LogH0_exact : hsum (q11EdgeS000G024082P00LogY ^ 2) 0 6 = q11EdgeS000G024082P00LogH0 := by
  have hBridge1 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt2 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge6 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge8 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P00LogH0 = N3.frac (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252) (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P00LogH1 = N3.frac (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761) (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755) := rfl
  have hInt19 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1983060951193082295441 : Int) * (6010344429504692202714072497346870061908513276653330139335046643494736879419317769358914051329761 : Int) * (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) = (3972959780457206159105415654950612243274248755782112161407523120725876683633603603452228621674425867762830050772639867 : Int) * 353177497644840077915281 * 17970248584746577559539699614180346142002065264697796533872761572047468937240292996904961548946755 := rfl
  have hBridge23 : ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH1) = N3.frac (3972959780457206159105415654950612243274248755782112161407523120725876683633603603452228621674425867762830050772639867) (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 + (3972959780457206159105415654950612243274248755782112161407523120725876683633603603452228621674425867762830050772639867 : Int) * 1) * (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) = (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252 : Int) * 1 * 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH1)) = N3.frac (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252) (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252 : Int) * 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 = (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252 : Int) * 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P00LogY ^ 2) * q11EdgeS000G024082P00LogH1)) = q11EdgeS000G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 0 5 q11EdgeS000G024082P00LogH1 q11EdgeS000G024082P00LogH0 q11EdgeS000G024082P00LogH1_exact hBridge32
theorem q11EdgeS000G024082P00LogP0_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P00LogP0 := by
  have hBridge1 : q11EdgeS000G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P00LogP1_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P00LogP1 := by
  have hBridge1 : q11EdgeS000G024082P00LogP1 = N3.frac (1983060951193082295441) (353177497644840077915281) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1983060951193082295441 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 1 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP0 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1983060951193082295441 : Int) * 353177497644840077915281 = (1983060951193082295441 : Int) * 353177497644840077915281 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP0 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 0 q11EdgeS000G024082P00LogP0 q11EdgeS000G024082P00LogP1 q11EdgeS000G024082P00LogP0_exact hBridge19
theorem q11EdgeS000G024082P00LogP2_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P00LogP2 := by
  have hBridge1 : q11EdgeS000G024082P00LogP2 = N3.frac (3932530736146812321874265621594765609384481) (124734344842671018782626569349099670871013308961) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP1 = N3.frac (1983060951193082295441) (353177497644840077915281) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124734344842671018782626569349099670871013308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1983060951193082295441 : Int) * (1983060951193082295441 : Int) * (124734344842671018782626569349099670871013308961 : Int) = (3932530736146812321874265621594765609384481 : Int) * 353177497644840077915281 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP1 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (3932530736146812321874265621594765609384481) (124734344842671018782626569349099670871013308961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124734344842671018782626569349099670871013308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124734344842671018782626569349099670871013308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3932530736146812321874265621594765609384481 : Int) * 124734344842671018782626569349099670871013308961 = (3932530736146812321874265621594765609384481 : Int) * 124734344842671018782626569349099670871013308961 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP1 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 1 q11EdgeS000G024082P00LogP1 q11EdgeS000G024082P00LogP2 q11EdgeS000G024082P00LogP1_exact hBridge19
theorem q11EdgeS000G024082P00LogP3_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P00LogP3 := by
  have hBridge1 : q11EdgeS000G024082P00LogP3 = N3.frac (7798448142219329780062011320668828167571753459471751762602451121) (44053363781903113855147547367814076945448790978085825689927962436133041) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP2 = N3.frac (3932530736146812321874265621594765609384481) (124734344842671018782626569349099670871013308961) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (124734344842671018782626569349099670871013308961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44053363781903113855147547367814076945448790978085825689927962436133041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3932530736146812321874265621594765609384481 : Int) * (1983060951193082295441 : Int) * (44053363781903113855147547367814076945448790978085825689927962436133041 : Int) = (7798448142219329780062011320668828167571753459471751762602451121 : Int) * 124734344842671018782626569349099670871013308961 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP2 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (7798448142219329780062011320668828167571753459471751762602451121) (44053363781903113855147547367814076945448790978085825689927962436133041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44053363781903113855147547367814076945448790978085825689927962436133041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44053363781903113855147547367814076945448790978085825689927962436133041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7798448142219329780062011320668828167571753459471751762602451121 : Int) * 44053363781903113855147547367814076945448790978085825689927962436133041 = (7798448142219329780062011320668828167571753459471751762602451121 : Int) * 44053363781903113855147547367814076945448790978085825689927962436133041 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP2 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 2 q11EdgeS000G024082P00LogP2 q11EdgeS000G024082P00LogP3 q11EdgeS000G024082P00LogP2_exact hBridge19
theorem q11EdgeS000G024082P00LogP4_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P00LogP4 := by
  have hBridge1 : q11EdgeS000G024082P00LogP4 = N3.frac (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361) (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP3 = N3.frac (7798448142219329780062011320668828167571753459471751762602451121) (44053363781903113855147547367814076945448790978085825689927962436133041) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (44053363781903113855147547367814076945448790978085825689927962436133041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7798448142219329780062011320668828167571753459471751762602451121 : Int) * (1983060951193082295441 : Int) * (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 : Int) = (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361 : Int) * 44053363781903113855147547367814076945448790978085825689927962436133041 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP3 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361) (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361 : Int) * 15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 = (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361 : Int) * 15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP3 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 3 q11EdgeS000G024082P00LogP3 q11EdgeS000G024082P00LogP4 q11EdgeS000G024082P00LogP3_exact hBridge19
theorem q11EdgeS000G024082P00LogP5_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P00LogP5 := by
  have hBridge1 : q11EdgeS000G024082P00LogP5 = N3.frac (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201) (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP4 = N3.frac (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361) (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15464797990739389632409703226553235163158494046047943965010481548561895033375683639361 : Int) * (1983060951193082295441 : Int) * (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 : Int) = (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201 : Int) * 15558656783330370181419653345610689300434688540863893102920139889218587824450470127190442899521 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP4 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201) (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201 : Int) * 5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 = (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201 : Int) * 5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP4 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 4 q11EdgeS000G024082P00LogP4 q11EdgeS000G024082P00LogP5 q11EdgeS000G024082P00LogP4_exact hBridge19
theorem q11EdgeS000G024082P00LogP6_exact : (q11EdgeS000G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P00LogP6 := by
  have hBridge1 : q11EdgeS000G024082P00LogP6 = N3.frac (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641) (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681) := rfl
  have hBridge2 : q11EdgeS000G024082P00LogP5 = N3.frac (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201) (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401) := rfl
  have hBridge3 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hInt4 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge8 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge10 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge9.trans hBridge8
  have hInt11 : (5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30667637013524521892189252513117369681924206074570991736956064839761871012269266943655439996311450698453201 : Int) * (1983060951193082295441 : Int) * (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 : Int) = (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641 : Int) * 5494967469451536917177100238739016966289070545176169989517751034341315007862426640488174187628785020413220670633480401 * 353177497644840077915281 := rfl
  have hBridge15 : (q11EdgeS000G024082P00LogP5 * (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641) (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641 : Int) * 1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 = (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641 : Int) * 1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 := rfl
  have hBridge19 : (q11EdgeS000G024082P00LogP5 * (q11EdgeS000G024082P00LogY ^ 2)) = q11EdgeS000G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00LogY ^ 2) 5 q11EdgeS000G024082P00LogP5 q11EdgeS000G024082P00LogP6 q11EdgeS000G024082P00LogP5_exact hBridge19
def q11EdgeS000G024082P00LogPositive : QI := ⟨((211166877623 : Rat) / 137438953472), ((844667510493 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P00LogPositive_exact : logPos q11EdgeS000G024082P00LogArgument q11EdgeS000G024082P00LogK = q11EdgeS000G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P00LogArgument q11EdgeS000G024082P00LogK q11EdgeS000G024082P00LogDown q11EdgeS000G024082P00LogUp q11EdgeS000G024082P00LogY q11EdgeS000G024082P00LogH0 q11EdgeS000G024082P00LogP6 q11EdgeS000G024082P00LogPositive
    q11EdgeS000G024082P00LogDown_exact q11EdgeS000G024082P00LogUp_exact q11EdgeS000G024082P00LogY_exact q11EdgeS000G024082P00LogH0_exact q11EdgeS000G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00LogDown = N3.frac (319409479465) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G024082P00LogUp = N3.frac (1277637917861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P00LogY = N3.frac (44531572521) (594287386409) := rfl
  have hBridge7 : q11EdgeS000G024082P00LogH0 = N3.frac (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252) (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385) := rfl
  have hBridge8 : q11EdgeS000G024082P00LogP6 = N3.frac (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641) (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319409479465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319409479464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594287386409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594287386408 rfl
  have hInt15 : (0 : Int) * 594287386409 ≤ (44531572521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44531572521 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44531572521 : Int) * (2119535435519298919272289007569472144264566408648607558125741671342132154710667860191399290858756658726852788244662594252 : Int) * (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) = (94386245957656979118650862486251066738006913237355989080345188074283905450264097588457186461344694515986492469808248607108935749292 : Int) * 594287386409 * 2115562475738841713113183591914521532021292159892825445964334148221406278027034256587947062237082232859089958193889954385 := rfl
  have hBridge21 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0) = N3.frac (94386245957656979118650862486251066738006913237355989080345188074283905450264097588457186461344694515986492469808248607108935749292) (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (94386245957656979118650862486251066738006913237355989080345188074283905450264097588457186461344694515986492469808248607108935749292 : Int) * (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) = (188772491915313958237301724972502133476013826474711978160690376148567810900528195176914372922689389031972984939616497214217871498584 : Int) * 1 * 1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) = N3.frac (188772491915313958237301724972502133476013826474711978160690376148567810900528195176914372922689389031972984939616497214217871498584) (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1153332853613881341388438146047831806962216299286528746820822659707431249853604904553286019462268930048531942668269244484135124787187533276990056642107529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44531572521 : Int) * (60815793426884115995667827209327628700077863308992833545560918890239159212557679076236128591268196680138874478064197757194156641 : Int) * (1153332853613881341388438146047831806962216299286528746820822659707431249853604904553286019462268930048531942668269244484135124787187533276990056642107529 : Int) = (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 594287386409 * 1940698860500693022354768101883844550070466880661181983476255759642932492192667059647948159657317937333249920769763783761854466196913451907681 := rfl
  have hBridge31 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) = N3.frac (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961) (1153332853613881341388438146047831806962216299286528746820822659707431249853604904553286019462268930048531942668269244484135124787187533276990056642107529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594287386409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44531572521 : Int) * (44531572521 : Int) * (353177497644840077915281 : Int) = (1983060951193082295441 : Int) * 594287386409 * 594287386409 := rfl
  have hBridge36 : (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) = N3.frac (1983060951193082295441) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082P00LogY ^ 2) = (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogY) := pow_two q11EdgeS000G024082P00LogY
  have hBridge38 : (q11EdgeS000G024082P00LogY ^ 2) = N3.frac (1983060951193082295441) (353177497644840077915281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353177497644840077915281 - (1983060951193082295441 : Int) * 1) * (353177497644840077915281 : Int) = (351194436693646995619840 : Int) * 1 * 353177497644840077915281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2)) = N3.frac (351194436693646995619840) (353177497644840077915281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1153332853613881341388438146047831806962216299286528746820822659707431249853604904553286019462268930048531942668269244484135124787187533276990056642107529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353177497644840077915281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1146856989888186838816569548461714547854785189421914748902431719952286126239398007298955980909553545860873537012080671448250811946296353712716881917378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351194436693646995619840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 353177497644840077915281 * (1146856989888186838816569548461714547854785189421914748902431719952286126239398007298955980909553545860873537012080671448250811946296353712716881917378560 : Int) = (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 1153332853613881341388438146047831806962216299286528746820822659707431249853604904553286019462268930048531942668269244484135124787187533276990056642107529 * (351194436693646995619840 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))) = N3.frac (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961) (1146856989888186838816569548461714547854785189421914748902431719952286126239398007298955980909553545860873537012080671448250811946296353712716881917378560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1146856989888186838816569548461714547854785189421914748902431719952286126239398007298955980909553545860873537012080671448250811946296353712716881917378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * (573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 : Int) = (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 1 * 1146856989888186838816569548461714547854785189421914748902431719952286126239398007298955980909553545860873537012080671448250811946296353712716881917378560 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2)))) = N3.frac (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961) (573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G024082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G024082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G024082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G024082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277637917861 : Int) * 274877906944 - (319409479465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277637917860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319409479465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1277637917860 : Int) = (1 : Int) * 1099511627776 * (319409479465 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) / q11EdgeS000G024082P00LogDown) = N3.frac (1) (1277637917860) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((188772491915313958237301724972502133476013826474711978160690376148567810900528195176914372922689389031972984939616497214217871498584 : Int) * 573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 - (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465) * (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) = (6629584896145263186715992965244870105957077606450422717068300718854125600169647819941498060499556351570478194314269729585472944358415915577907300831059659 : Int) * 1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 * 573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) = N3.frac (6629584896145263186715992965244870105957077606450422717068300718854125600169647819941498060499556351570478194314269729585472944358415915577907300831059659) (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6629584896145263186715992965244870105957077606450422717068300718854125600169647819941498060499556351570478194314269729585472944358415915577907300831059659 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) * (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Int) = (6469728274605070983745989122919153008289238529548130946407439982037256176171631914511877181022619519606869141805180240214952513111373430904053659774194267488891871516379 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogK : Rat) * L2.lo)) = N3.frac (6469728274605070983745989122919153008289238529548130946407439982037256176171631914511877181022619519606869141805180240214952513111373430904053659774194267488891871516379) (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((188772491915313958237301724972502133476013826474711978160690376148567810900528195176914372922689389031972984939616497214217871498584 : Int) * 573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 + (2708222915411445122524057969198670345106478328291139398503427617184083957508077539678853448082341267822495729171231846118177135936125261961 : Int) * 1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465) * (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) = (6629584896145680253044966327793738810884334201683569114730857554321495128022694168870954304440666895001482874869514393927765314062718114856841464121401653 : Int) * 1257252094491789712930982059640263825798688320641709767832593997576448752835230593393161349667725260887838510833263935064421878953465 * 573428494944093419408284774230857273927392594710957374451215859976143063119699003649477990454776772930436768506040335724125405973148176856358440958689280 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) = N3.frac (6629584896145680253044966327793738810884334201683569114730857554321495128022694168870954304440666895001482874869514393927765314062718114856841464121401653) (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277637917860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6629584896145680253044966327793738810884334201683569114730857554321495128022694168870954304440666895001482874869514393927765314062718114856841464121401653 : Int) * 1277637917860 + (1 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) * (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) = (6629584896180239335468452654562044706892767191485919242198718707514229489766289373051737041562217625669477117827762933627977860046961056445654282559037749 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 * 1277637917860 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) / q11EdgeS000G024082P00LogDown)) = N3.frac (6629584896180239335468452654562044706892767191485919242198718707514229489766289373051737041562217625669477117827762933627977860046961056445654282559037749) (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6629584896180239335468452654562044706892767191485919242198718707514229489766289373051737041562217625669477117827762933627977860046961056445654282559037749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560) * (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Int) = (6469728274608406569229613359744959147999146580110708055297519141606576027595098482080328586813243653733629484788762624999058975402945558491301727081460780286808207567141 : Int) * 44153994110695193294437927615776010092409229792743717832743621218163015860216823281009805265017811515643631174965105850757656259932409617939599953819074560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) / q11EdgeS000G024082P00LogDown)) + ((q11EdgeS000G024082P00LogK : Rat) * L2.hi)) = N3.frac (6469728274608406569229613359744959147999146580110708055297519141606576027595098482080328586813243653733629484788762624999058975402945558491301727081460780286808207567141) (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689335020984 : Int) * 4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 ≤ (6469728274605070983745989122919153008289238529548130946407439982037256176171631914511877181022619519606869141805180240214952513111373430904053659774194267488891871516379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3119283012625694643922327237071465453155758408324219581358707094839918173846282106056316528826953173308904920717719647583276743327323714720811425655457649428923735343104 rfl
  have hInt114 : (6469728274605070983745989122919153008289238529548130946407439982037256176171631914511877181022619519606869141805180240214952513111373430904053659774194267488891871516379 : Int) * 1099511627776 < ((1689335020984 : Int)+1) * 4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091570002386588041780752712858345079643888903148074065715383978974761530840533468685982099504976178082279998159415233508571273405121965700979646600542350571076264656895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogK : Rat) * L2.lo))) = N3.frac (1689335020984) 1099511627776 := root129_rdn_cert (1689335020984 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689335020986 : Int)-1) * 4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 < (6469728274608406569229613359744959147999146580110708055297519141606576027595098482080328586813243653733629484788762624999058975402945558491301727081460780286808207567141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575945022299092782487079322997528029702180642098863329841532968831434861062962015718671853199840857240448339613455454378661856161555979621632992891584441664081720508415 rfl
  have hInt118 : (6469728274608406569229613359744959147999146580110708055297519141606576027595098482080328586813243653733629484788762624999058975402945558491301727081460780286808207567141 : Int) * 1099511627776 ≤ (1689335020986 : Int) * 4210853015012282685703079949929810532799647311472293647074091073814679704686815574742298628331929351391184918877134881091848016732445680421791072256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634907992713189903216000626932282503097466669373430317232558104983244843623853559023626775132088494150736579263679426713186160570889700800158079364415558335918279491584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) / q11EdgeS000G024082P00LogDown)) + ((q11EdgeS000G024082P00LogK : Rat) * L2.hi))) = N3.frac (1689335020986) 1099511627776 := root129_rup_cert (1689335020986 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082P00LogPositive.lo = N3.frac (211166877623) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G024082P00LogPositive.hi = N3.frac (844667510493) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689335020984 : Int) * 137438953472 = (211166877623 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogK : Rat) * L2.lo))) = q11EdgeS000G024082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689335020986 : Int) * 549755813888 = (844667510493 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P00LogY * q11EdgeS000G024082P00LogP6) / ((1 : Rat) - (q11EdgeS000G024082P00LogY ^ 2))))) + ((q11EdgeS000G024082P00LogUp - q11EdgeS000G024082P00LogDown) / q11EdgeS000G024082P00LogDown)) + ((q11EdgeS000G024082P00LogK : Rat) * L2.hi))) = q11EdgeS000G024082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082P00LogValue : QI := ⟨((211166877623 : Rat) / 137438953472), ((844667510493 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P00LogValue_exact : logI q11EdgeS000G024082P00LogArgument = q11EdgeS000G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P00LogArgument q11EdgeS000G024082P00LogK q11EdgeS000G024082P00LogPositive q11EdgeS000G024082P00LogValue q11EdgeS000G024082P00LogK_exact q11EdgeS000G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00LogArgument = N3.frac (116282589017168253616993072608951908111085841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (116282589017168253616993072608951908111085841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116282589017168253616993072608951908111085840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P00LogPositive.lo = N3.frac (211166877623) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G024082P00LogPositive.hi = N3.frac (844667510493) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082P00LogValue.lo = N3.frac (211166877623) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G024082P00LogValue.hi = N3.frac (844667510493) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (211166877623 : Int) * 137438953472 = (211166877623 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G024082P00LogPositive.lo = q11EdgeS000G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844667510493 : Int) * 549755813888 = (844667510493 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082P00LogPositive.hi = q11EdgeS000G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P00AtanMagnitude : Rat := ((10781293257249723192471 : Rat) / 215185311650000000000)
def q11EdgeS000G024082P00AtanReduced : Rat := ((215185311650000000000 : Rat) / 10781293257249723192471)
def q11EdgeS000G024082P00AtanRatio : Rat := ((215185311650000000000 : Rat) / 10781293257249723192471)
def q11EdgeS000G024082P00AtanDown : Rat := ((21945303465 : Rat) / 1099511627776)
def q11EdgeS000G024082P00AtanUp : Rat := ((10972651733 : Rat) / 549755813888)
def q11EdgeS000G024082P00AtanIndex : Nat := 0
theorem q11EdgeS000G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P00AtanArgument = q11EdgeS000G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P00AtanArgument = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (10781293257249723192471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781293257249723192471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P00AtanMagnitude = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781293257249723192471 : Int) * 215185311650000000000 = (10781293257249723192471 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P00AtanArgument = q11EdgeS000G024082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P00AtanMagnitude = q11EdgeS000G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P00AtanMagnitude = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (10781293257249723192471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10566107945599723192470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (10781293257249723192471 : Int) = (215185311650000000000 : Int) * 1 * (10781293257249723192471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P00AtanMagnitude) = N3.frac (215185311650000000000) (10781293257249723192471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P00AtanReduced = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hInt14 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 10781293257249723192471 = (215185311650000000000 : Int) * 10781293257249723192471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P00AtanMagnitude) = q11EdgeS000G024082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P00AtanIndex_exact : atIdx q11EdgeS000G024082P00AtanReduced = q11EdgeS000G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P00AtanReduced = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781293257249723192471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781293257249723192470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 10781293257249723192471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9059810764049723192470 rfl
  have hBridge13 : q11EdgeS000G024082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P00AtanIndex]
theorem q11EdgeS000G024082P00AtanRatio_exact : (q11EdgeS000G024082P00AtanReduced - (q11EdgeS000G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P00AtanReduced * ((q11EdgeS000G024082P00AtanIndex : Rat) / 4)) = q11EdgeS000G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P00AtanReduced = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 10781293257249723192471) * (10781293257249723192471 : Int) = (215185311650000000000 : Int) * 10781293257249723192471 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P00AtanReduced - ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (10781293257249723192471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781293257249723192471 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P00AtanReduced * ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P00AtanReduced * ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (10781293257249723192471 : Int) = (215185311650000000000 : Int) * 10781293257249723192471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P00AtanReduced - ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P00AtanReduced * ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (10781293257249723192471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P00AtanRatio = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hInt35 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781293257249723192471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 10781293257249723192471 = (215185311650000000000 : Int) * 10781293257249723192471 := rfl
  have hBridge38 : ((q11EdgeS000G024082P00AtanReduced - ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P00AtanReduced * ((q11EdgeS000G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P00AtanDown_exact : rdn q11EdgeS000G024082P00AtanRatio = q11EdgeS000G024082P00AtanDown := by
  have hBridge1 : q11EdgeS000G024082P00AtanRatio = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hInt2 : 0 < (10781293257249723192471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21945303465 : Int) * 10781293257249723192471 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10273869644375301787985 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((21945303465 : Int)+1) * 10781293257249723192471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507423612874421404485 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P00AtanRatio) = N3.frac (21945303465) 1099511627776 := root129_rdn_cert (21945303465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21945303465 : Int) * 1099511627776 = (21945303465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P00AtanRatio) = q11EdgeS000G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P00AtanUp_exact : rup q11EdgeS000G024082P00AtanRatio = q11EdgeS000G024082P00AtanUp := by
  have hBridge1 : q11EdgeS000G024082P00AtanRatio = N3.frac (215185311650000000000) (10781293257249723192471) := rfl
  have hInt2 : 0 < (10781293257249723192471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21945303466 : Int)-1) * 10781293257249723192471 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10273869644375301787984 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (21945303466 : Int) * 10781293257249723192471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507423612874421404486 rfl
  have hBridge5 : (rup q11EdgeS000G024082P00AtanRatio) = N3.frac (21945303466) 1099511627776 := root129_rup_cert (21945303466 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P00AtanUp = N3.frac (10972651733) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21945303466 : Int) * 549755813888 = (10972651733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P00AtanRatio) = q11EdgeS000G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P00AtanH0 : Rat := ((198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G024082P00AtanH1 : Rat := ((164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G024082P00AtanH2 : Rat := ((136008524017079164805071526396470596122581222000349894564458169111763292877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082P00AtanH3 : Rat := ((16071538467780456429731630567232510575568071470311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082P00AtanH4 : Rat := ((13293849648663382452711911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P00AtanP1 : Rat := ((481596344170941006225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P00AtanP2 : Rat := ((231935038718815463304503310409215488750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P00AtanP3 : Rat := ((111699066732127180035543603166336682745668939874887005597640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P00AtanP4 : Rat := ((53793862185498428109730832027442125073517731873774643651873470370912895923437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P00AtanP5 : Rat := ((25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P00AtanP6 : Rat := ((12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P00AtanH6_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 6 0 = q11EdgeS000G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P00AtanH5_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 5 1 = q11EdgeS000G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-481596344170941006225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH6)) = q11EdgeS000G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 5 0 q11EdgeS000G024082P00AtanH6 q11EdgeS000G024082P00AtanH5 q11EdgeS000G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e6c70438d3d5b27 : q11EdgeS000G024082P00AtanH4 = N3.frac (13293849648663382452711911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanH4_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 4 2 = q11EdgeS000G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH4 = N3.frac (13293849648663382452711911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e6c70438d3d5b27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-481596344170941006225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-481596344170941006225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH5) = N3.frac (-481596344170941006225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-481596344170941006225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293849648663382452711911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH5)) = N3.frac (13293849648663382452711911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293849648663382452711911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293849648663382452711911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH5)) = q11EdgeS000G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 4 1 q11EdgeS000G024082P00AtanH5 q11EdgeS000G024082P00AtanH4 q11EdgeS000G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e667336c667ec65 : q11EdgeS000G024082P00AtanH3 = N3.frac (16071538467780456429731630567232510575568071470311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanH3_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 3 3 = q11EdgeS000G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH3 = N3.frac (16071538467780456429731630567232510575568071470311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e667336c667ec65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH4 = N3.frac (13293849648663382452711911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e6c70438d3d5b27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-481596344170941006225 : Int) * (13293849648663382452711911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-711363265639381501271798949514662949598071775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH4) = N3.frac (-711363265639381501271798949514662949598071775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-711363265639381501271798949514662949598071775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071538467780456429731630567232510575568071470311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH4)) = N3.frac (16071538467780456429731630567232510575568071470311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071538467780456429731630567232510575568071470311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071538467780456429731630567232510575568071470311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH4)) = q11EdgeS000G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 3 2 q11EdgeS000G024082P00AtanH4 q11EdgeS000G024082P00AtanH3 q11EdgeS000G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f297fe1dfd9ed8d4 : q11EdgeS000G024082P00AtanH2 = N3.frac (136008524017079164805071526396470596122581222000349894564458169111763292877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanH2_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 2 4 = q11EdgeS000G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH2 = N3.frac (136008524017079164805071526396470596122581222000349894564458169111763292877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f297fe1dfd9ed8d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH3 = N3.frac (16071538467780456429731630567232510575568071470311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e667336c667ec65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-481596344170941006225 : Int) * (16071538467780456429731630567232510575568071470311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7739994171285714568476232146825919227007611814553042181101677553685975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH3) = N3.frac (-7739994171285714568476232146825919227007611814553042181101677553685975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7739994171285714568476232146825919227007611814553042181101677553685975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136008524017079164805071526396470596122581222000349894564458169111763292877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH3)) = N3.frac (136008524017079164805071526396470596122581222000349894564458169111763292877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136008524017079164805071526396470596122581222000349894564458169111763292877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136008524017079164805071526396470596122581222000349894564458169111763292877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH3)) = q11EdgeS000G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 2 3 q11EdgeS000G024082P00AtanH3 q11EdgeS000G024082P00AtanH2 q11EdgeS000G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bbf4d33ece9c25d4 : q11EdgeS000G024082P00AtanH1 = N3.frac (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanH1_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 1 5 = q11EdgeS000G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH1 = N3.frac (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbf4d33ece9c25d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH2 = N3.frac (136008524017079164805071526396470596122581222000349894564458169111763292877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f297fe1dfd9ed8d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-481596344170941006225 : Int) * (136008524017079164805071526396470596122581222000349894564458169111763292877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-13100241588542190655870502257660253260289004869648098695211688972816013358570094691282751031865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH2) = N3.frac (-13100241588542190655870502257660253260289004869648098695211688972816013358570094691282751031865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-13100241588542190655870502257660253260289004869648098695211688972816013358570094691282751031865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH2)) = N3.frac (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH2)) = q11EdgeS000G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 1 4 q11EdgeS000G024082P00AtanH2 q11EdgeS000G024082P00AtanH1 q11EdgeS000G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9ed329473a9935c : q11EdgeS000G024082P00AtanH0 = N3.frac (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanH0_exact : hsum (-q11EdgeS000G024082P00AtanDown ^ 2) 0 6 = q11EdgeS000G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge8 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (-481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P00AtanH0 = N3.frac (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9ed329473a9935c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P00AtanH1 = N3.frac (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbf4d33ece9c25d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-481596344170941006225 : Int) * (164431701041144449772449059868282532064627381206853318989836568735392470845033612067694232441020757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-26396568695741427005854903842826134525942266835077699147652408624857760324008047621818281514759915702803178055897070775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH1) = N3.frac (-26396568695741427005854903842826134525942266835077699147652408624857760324008047621818281514759915702803178055897070775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-26396568695741427005854903842826134525942266835077699147652408624857760324008047621818281514759915702803178055897070775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH1)) = N3.frac (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P00AtanDown ^ 2)) * q11EdgeS000G024082P00AtanH1)) = q11EdgeS000G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P00AtanDown ^ 2) 0 5 q11EdgeS000G024082P00AtanH1 q11EdgeS000G024082P00AtanH0 q11EdgeS000G024082P00AtanH1_exact hBridge33
theorem q11EdgeS000G024082P00AtanP0_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_735f7cb05fa91713 : q11EdgeS000G024082P00AtanP1 = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP1_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP1 = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_735f7cb05fa91713
  have hBridge2 : q11EdgeS000G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP0 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481596344170941006225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (481596344170941006225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP0 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 0 q11EdgeS000G024082P00AtanP0 q11EdgeS000G024082P00AtanP1 q11EdgeS000G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_783b162d3a7995ab : q11EdgeS000G024082P00AtanP2 = N3.frac (231935038718815463304503310409215488750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP2_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP2 = N3.frac (231935038718815463304503310409215488750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_783b162d3a7995ab
  have hBridge2 : q11EdgeS000G024082P00AtanP1 = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_735f7cb05fa91713
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481596344170941006225 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (231935038718815463304503310409215488750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP1 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (231935038718815463304503310409215488750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231935038718815463304503310409215488750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (231935038718815463304503310409215488750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP1 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 1 q11EdgeS000G024082P00AtanP1 q11EdgeS000G024082P00AtanP2 q11EdgeS000G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86cdc682bca116ac : q11EdgeS000G024082P00AtanP3 = N3.frac (111699066732127180035543603166336682745668939874887005597640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP3_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP3 = N3.frac (111699066732127180035543603166336682745668939874887005597640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86cdc682bca116ac
  have hBridge2 : q11EdgeS000G024082P00AtanP2 = N3.frac (231935038718815463304503310409215488750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_783b162d3a7995ab
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231935038718815463304503310409215488750625 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (111699066732127180035543603166336682745668939874887005597640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP2 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (111699066732127180035543603166336682745668939874887005597640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111699066732127180035543603166336682745668939874887005597640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (111699066732127180035543603166336682745668939874887005597640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP2 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 2 q11EdgeS000G024082P00AtanP2 q11EdgeS000G024082P00AtanP3 q11EdgeS000G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd546296f7fb816a : q11EdgeS000G024082P00AtanP4 = N3.frac (53793862185498428109730832027442125073517731873774643651873470370912895923437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP4_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP4 = N3.frac (53793862185498428109730832027442125073517731873774643651873470370912895923437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd546296f7fb816a
  have hBridge2 : q11EdgeS000G024082P00AtanP3 = N3.frac (111699066732127180035543603166336682745668939874887005597640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86cdc682bca116ac
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111699066732127180035543603166336682745668939874887005597640625 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (53793862185498428109730832027442125073517731873774643651873470370912895923437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP3 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (53793862185498428109730832027442125073517731873774643651873470370912895923437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53793862185498428109730832027442125073517731873774643651873470370912895923437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (53793862185498428109730832027442125073517731873774643651873470370912895923437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP3 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 3 q11EdgeS000G024082P00AtanP3 q11EdgeS000G024082P00AtanP4 q11EdgeS000G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb5da3bf1aa88c0a : q11EdgeS000G024082P00AtanP5 = N3.frac (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP5_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP5 = N3.frac (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb5da3bf1aa88c0a
  have hBridge2 : q11EdgeS000G024082P00AtanP4 = N3.frac (53793862185498428109730832027442125073517731873774643651873470370912895923437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd546296f7fb816a
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53793862185498428109730832027442125073517731873774643651873470370912895923437890625 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP4 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP4 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 4 q11EdgeS000G024082P00AtanP4 q11EdgeS000G024082P00AtanP5 q11EdgeS000G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4fda6f16aefcc42 : q11EdgeS000G024082P00AtanP6 = N3.frac (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanP6_exact : (q11EdgeS000G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P00AtanP6 = N3.frac (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4fda6f16aefcc42
  have hBridge2 : q11EdgeS000G024082P00AtanP5 = N3.frac (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb5da3bf1aa88c0a
  have hBridge3 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21945303465 : Int) * (21945303465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (481596344170941006225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P00AtanDown ^ 2) = (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanDown) := pow_two q11EdgeS000G024082P00AtanDown
  have hBridge10 : (q11EdgeS000G024082P00AtanDown ^ 2) = N3.frac (481596344170941006225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25906927367371469726111278432727448247674284562601561049527864355966034250766766437053048584728994140625 : Int) * (481596344170941006225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P00AtanP5 * (q11EdgeS000G024082P00AtanDown ^ 2)) = N3.frac (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P00AtanP5 * (q11EdgeS000G024082P00AtanDown ^ 2)) = q11EdgeS000G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P00AtanDown ^ 2) 5 q11EdgeS000G024082P00AtanP5 q11EdgeS000G024082P00AtanP6 q11EdgeS000G024082P00AtanP5_exact hBridge19
def q11EdgeS000G024082P00AtanSeries : QI := ⟨((68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Rat) / (1001 * 2 ^ 520)), ((68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P00AtanShifted : QI := ⟨((68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Rat) / (1001 * 2 ^ 520)), ((68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082P00AtanPositive : QI := ⟨((508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082P00AtanValue : QI := ⟨((106572902257 : Rat) / 68719476736), ((852583218057 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e41fe00943313a9b : q11EdgeS000G024082P00AtanSeries.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86757e0f0c467435 : q11EdgeS000G024082P00AtanSeries.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanSeries_exact : atser q11EdgeS000G024082P00AtanRatio = q11EdgeS000G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P00AtanRatio q11EdgeS000G024082P00AtanDown q11EdgeS000G024082P00AtanUp q11EdgeS000G024082P00AtanH0 q11EdgeS000G024082P00AtanP6 q11EdgeS000G024082P00AtanSeries
    q11EdgeS000G024082P00AtanDown_exact q11EdgeS000G024082P00AtanUp_exact q11EdgeS000G024082P00AtanH0_exact q11EdgeS000G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00AtanDown = N3.frac (21945303465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P00AtanUp = N3.frac (10972651733) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082P00AtanH0 = N3.frac (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9ed329473a9935c
  have hBridge7 : q11EdgeS000G024082P00AtanP6 = N3.frac (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4fda6f16aefcc42
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21945303465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21945303465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (21945303465 : Int) * (198806844043996219976499921340389088188861403781015132788813118045005009134972763938860873921055853104861741063845659919177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (4362876523464424858697185942363468101479210738800275494807775632670502452912074449148110584612675149600653374514344946849526638048305 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) = N3.frac (4362876523464424858697185942363468101479210738800275494807775632670502452912074449148110584612675149600653374514344946849526638048305) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21945303465 : Int) * (12476681508828200942378342298706176116140712922798606149333517249523216877532199389535539364999264057699808302330566650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) = N3.frac (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat)) = N3.frac (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4362876523464424858697185942363468101479210738800275494807775632670502452912074449148110584612675149600653374514344946849526638048305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) - ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat))) = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4362876523464424858697185942363468101479210738800275494807775632670502452912074449148110584612675149600653374514344946849526638048305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (273804561947388946230491700588752711738443029732262529026139143536599120940453855912245156767362249247889563066970751888230826416015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (68567123001086498576163562094603214473884419092641408668305465982496159628292777039257523258205816166336072230703987889205489767044511357097222739840141014965 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) + ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat))) = N3.frac (68567123001086498576163562094603214473884419092641408668305465982496159628292777039257523258205816166336072230703987889205489767044511357097222739840141014965) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10972651733 : Int) * 1099511627776 - (21945303465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P00AtanUp - q11EdgeS000G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((68567123001086498576163562094603214473884419092641408668305465982496159628292777039257523258205816166336072230703987889205489767044511357097222739840141014965 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) + ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P00AtanUp - q11EdgeS000G024082P00AtanDown)) = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P00AtanSeries.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41fe00943313a9b
  have hBridge52 : q11EdgeS000G024082P00AtanSeries.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86757e0f0c467435
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) - ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat))) = q11EdgeS000G024082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanH0) + ((q11EdgeS000G024082P00AtanDown * q11EdgeS000G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P00AtanUp - q11EdgeS000G024082P00AtanDown)) = q11EdgeS000G024082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ffa1fb05b82c8077 : q11EdgeS000G024082P00AtanShifted.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b251685091e9b6a : q11EdgeS000G024082P00AtanShifted.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanShifted_exact : atanS q11EdgeS000G024082P00AtanReduced = q11EdgeS000G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P00AtanReduced q11EdgeS000G024082P00AtanRatio q11EdgeS000G024082P00AtanIndex q11EdgeS000G024082P00AtanSeries q11EdgeS000G024082P00AtanShifted
    q11EdgeS000G024082P00AtanIndex_exact q11EdgeS000G024082P00AtanRatio_exact q11EdgeS000G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00AtanSeries.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41fe00943313a9b
  have hBridge5 : q11EdgeS000G024082P00AtanSeries.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86757e0f0c467435
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P00AtanSeries.lo) = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P00AtanSeries.hi) = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P00AtanShifted.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffa1fb05b82c8077
  have hBridge17 : q11EdgeS000G024082P00AtanShifted.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b251685091e9b6a
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P00AtanSeries.lo) = q11EdgeS000G024082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P00AtanSeries.hi) = q11EdgeS000G024082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_82a0a20414033f75 : q11EdgeS000G024082P00AtanPositive.lo = N3.frac (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8ab9aa8c345d613 : q11EdgeS000G024082P00AtanPositive.hi = N3.frac (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P00AtanPositive_exact : atanP q11EdgeS000G024082P00AtanMagnitude = q11EdgeS000G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P00AtanMagnitude q11EdgeS000G024082P00AtanReduced q11EdgeS000G024082P00AtanShifted q11EdgeS000G024082P00AtanPositive
    q11EdgeS000G024082P00AtanReduced_exact q11EdgeS000G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00AtanMagnitude = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (10781293257249723192471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10566107945599723192470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P00AtanShifted.lo = N3.frac (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffa1fb05b82c8077
  have hBridge24 : q11EdgeS000G024082P00AtanShifted.hi = N3.frac (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b251685091e9b6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (68567123004211368875029870318216193300907378564695755409113102104506175744877774149816108643946242575502627693834974647258017796562854780752190313431737481141 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P00AtanShifted.hi) = N3.frac (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (68567123001086498576121396192063316576164923370750740750697745755917391198822751611152886993580986272525586476561814102821314774332197861306435192572074608715 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P00AtanShifted.lo) = N3.frac (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P00AtanPositive.lo = N3.frac (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82a0a20414033f75
  have hBridge46 : q11EdgeS000G024082P00AtanPositive.hi = N3.frac (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8ab9aa8c345d613
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P00AtanShifted.hi) = q11EdgeS000G024082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P00AtanShifted.lo) = q11EdgeS000G024082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P00AtanValue_exact : atanI q11EdgeS000G024082P00AtanArgument = q11EdgeS000G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P00AtanArgument q11EdgeS000G024082P00AtanMagnitude q11EdgeS000G024082P00AtanPositive q11EdgeS000G024082P00AtanValue
    q11EdgeS000G024082P00AtanMagnitude_exact q11EdgeS000G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00AtanArgument = N3.frac (10781293257249723192471) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (10781293257249723192471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781293257249723192471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P00AtanPositive.lo = N3.frac (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82a0a20414033f75
  have hBridge10 : q11EdgeS000G024082P00AtanPositive.hi = N3.frac (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8ab9aa8c345d613
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705166436112 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181261150406646702457721182905912457334276477999036633550747729079383216623609943419550085560884269502530272930620706462715624996867735209013044613779716088901416527748661248 rfl
  have hInt13 : (508158106883223700394221435875375857512562089257989521514526585080947630441759485380629414480370394132036247568665979606027379136517232156546155895568112797314629940309624923 : Int) * 1099511627776 < ((1705166436112 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 146405249443757098730599105746530217802609390809874151876529736867039776396497979524265250680938736628273484150548056645307022383375392635625140997916821511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P00AtanPositive.lo) = N3.frac (1705166436112) 1099511627776 := root129_rdn_cert (1705166436112 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705166436114 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181261152212433201134984612383163870419466514527806644149341017442921886227414418301938391909850551232066574156606306796208075020432409254048962209258725567319828135344603135 rfl
  have hInt17 : (508158106883521711250476741191407287522068759441519013052062454506453974887280331494337437882280974821792044641842215812870506105042912485552699331220745870507890753622013861 : Int) * 1099511627776 ≤ (1705166436114 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146405247637970600053335676269278804717419354281104141277936448503501106792693504641876944331972454898737182924562456311814572359810718590589223402437812032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082P00AtanPositive.hi) = N3.frac (1705166436114) 1099511627776 := root129_rup_cert (1705166436114 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P00AtanValue.lo = N3.frac (106572902257) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G024082P00AtanValue.hi = N3.frac (852583218057) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705166436112 : Int) * 68719476736 = (106572902257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P00AtanPositive.lo) = q11EdgeS000G024082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705166436114 : Int) * 549755813888 = (852583218057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P00AtanPositive.hi) = q11EdgeS000G024082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P00 : EV := ⟨⟨((-237978186583 : Rat) / 549755813888), ((-475956373163 : Rat) / 1099511627776)⟩, ⟨((211166877623 : Rat) / 274877906944), ((844667510493 : Rat) / 1099511627776)⟩, ⟨((106572902257 : Rat) / 68719476736), ((852583218057 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G024082P00AtU_exact : edge q11EdgeS000G024082P00U q11EdgeS000G024082Y = q11EdgeS000G024082P00 := by
  refine q11Edge082_exact q11EdgeS000G024082P00U q11EdgeS000G024082Y q11EdgeS000G024082P00LogArgument q11EdgeS000G024082P00AtanArgument q11EdgeS000G024082P00LogValue q11EdgeS000G024082P00AtanValue q11EdgeS000G024082P00
    q11EdgeS000G024082P00LogArgument_exact q11EdgeS000G024082P00AtanArgument_exact q11EdgeS000G024082P00LogValue_exact q11EdgeS000G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P00U = N3.frac (10781293257249723192471) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (10781293257249723192471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781293257249723192471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P00LogValue.lo = N3.frac (211166877623) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G024082P00LogValue.hi = N3.frac (844667510493) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (211166877623 : Int) * (274877906944 : Int) = (211166877623 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) = N3.frac (211166877623) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844667510493 : Int) * (1099511627776 : Int) = (844667510493 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) = N3.frac (844667510493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P00AtanValue.lo = N3.frac (106572902257) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G024082P00AtanValue.hi = N3.frac (852583218057) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((211166877623 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63711029321 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-63711029321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781293257249723192471 : Int) * (-63711029321 : Int) * (1374874961926256708971009146880000 : Int) = (-686887290830936710134653607442191 : Int) * 5001765973888747645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (-686887290830936710134653607442191) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (106572902257 : Int) * (537060532002444026941800448 : Int) = (35832692477527395928203125 : Int) * 1000353194777749529 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.lo) = N3.frac (35832692477527395928203125) (537060532002444026941800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-686887290830936710134653607442191 : Int) * 537060532002444026941800448 + (35832692477527395928203125 : Int) * 1374874961926256708971009146880000) * (1374874961926256708971009146880000 : Int) = (-595155598088466576558453607442191 : Int) * 1374874961926256708971009146880000 * 537060532002444026941800448 := rfl
  have hBridge57 : ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.lo)) = N3.frac (-595155598088466576558453607442191) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844667510493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254844117283 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254844117283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781293257249723192471 : Int) * (-254844117283 : Int) * (5499499847705026835884036587520000 : Int) = (-2747549163312965547281364706576293 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2747549163312965547281364706576293) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (852583218057 : Int) * (4296484256019552215534403584 : Int) = (286661539820555394475078125 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.hi) = N3.frac (286661539820555394475078125) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2747549163312965547281364706576293 : Int) * 4296484256019552215534403584 + (286661539820555394475078125 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-2380622392342654642353264706576293 : Int) * 5499499847705026835884036587520000 * 4296484256019552215534403584 := rfl
  have hBridge77 : ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.hi)) = N3.frac (-2380622392342654642353264706576293) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374874961926256708971009146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-475956373166 : Int) * 1374874961926256708971009146880000 ≤ (-595155598088466576558453607442191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 914760704961239455873850392182784 rfl
  have hInt80 : (-595155598088466576558453607442191 : Int) * 1099511627776 < ((-475956373166 : Int)+1) * 1374874961926256708971009146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460114256965017253097158754697215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.lo))) = N3.frac (-475956373166) 1099511627776 := root129_rdn_cert (-475956373166 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-475956373163 : Int)-1) * 5499499847705026835884036587520000 < (-2380622392342654642353264706576293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4987397927815515124787336951365631 rfl
  have hInt84 : (-2380622392342654642353264706576293 : Int) * 1099511627776 ≤ (-475956373163 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512101919889511711096699636154368 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.hi))) = N3.frac (-475956373163) 1099511627776 := root129_rup_cert (-475956373163 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P00.g.lo = N3.frac (-237978186583) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-475956373166 : Int) * 549755813888 = (-237978186583 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.lo))) = q11EdgeS000G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P00.g.hi = N3.frac (-475956373163) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-475956373163 : Int) * 1099511627776 = (-475956373163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P00AtanValue.hi))) = q11EdgeS000G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P00.l.lo = N3.frac (211166877623) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211166877623 : Int) * 274877906944 = (211166877623 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.lo) = q11EdgeS000G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P00.l.hi = N3.frac (844667510493) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844667510493 : Int) * 1099511627776 = (844667510493 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P00LogValue.hi) = q11EdgeS000G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P00.a.lo = N3.frac (106572902257) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106572902257 : Int) * 68719476736 = (106572902257 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G024082P00AtanValue.lo = q11EdgeS000G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P00.a.hi = N3.frac (852583218057) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852583218057 : Int) * 549755813888 = (852583218057 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G024082P00AtanValue.hi = q11EdgeS000G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P00_exact : edge (q11EdgeS000G024082X - pinnedEdge 0) q11EdgeS000G024082Y = q11EdgeS000G024082P00 := by
  rw [q11EdgeS000G024082P00U_exact]
  exact q11EdgeS000G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
