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
def q11EdgeS000G024082P01U : Rat := ((5078036255256814868423 : Rat) / 2500882986944373822500)
def q11EdgeS000G024082P01LogArgument : Rat := ((25798028389290132356846676228373122802506929 : Rat) / 6254415714387813047119909886623261506250000)
def q11EdgeS000G024082P01AtanArgument : Rat := ((5078036255256814868423 : Rat) / 107592655825000000000)
theorem q11EdgeS000G024082P01U_exact : q11EdgeS000G024082X - pinnedEdge 1 = q11EdgeS000G024082P01U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (12 : Int) * 5001765973888747645000) * (2500882986944373822500 : Int) = (5078036255256814868423 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 1) = N3.frac (5078036255256814868423) (2500882986944373822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P01U = N3.frac (5078036255256814868423) (2500882986944373822500) := rfl
  have hInt9 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078036255256814868423 : Int) * 2500882986944373822500 = (5078036255256814868423 : Int) * 2500882986944373822500 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 1) = q11EdgeS000G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P01LogArgument_exact : q11EdgeS000G024082P01U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P01LogArgument := by
  have hBridge1 : q11EdgeS000G024082P01U = N3.frac (5078036255256814868423) (2500882986944373822500) := rfl
  have hInt2 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078036255256814868423 : Int) * (5078036255256814868423 : Int) * (6254415714387813047119909886623261506250000 : Int) = (25786452209702655450416051228373122802506929 : Int) * 2500882986944373822500 * 2500882986944373822500 := rfl
  have hBridge6 : (q11EdgeS000G024082P01U * q11EdgeS000G024082P01U) = N3.frac (25786452209702655450416051228373122802506929) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01U ^ 2) = (q11EdgeS000G024082P01U * q11EdgeS000G024082P01U) := pow_two q11EdgeS000G024082P01U
  have hBridge8 : (q11EdgeS000G024082P01U ^ 2) = N3.frac (25786452209702655450416051228373122802506929) (6254415714387813047119909886623261506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25786452209702655450416051228373122802506929 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 6254415714387813047119909886623261506250000) * (6254415714387813047119909886623261506250000 : Int) = (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P01U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P01LogArgument = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := rfl
  have hInt23 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 = (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P01U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P01AtanArgument_exact : q11EdgeS000G024082P01U / q11EdgeS000G024082Y = q11EdgeS000G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P01U = N3.frac (5078036255256814868423) (2500882986944373822500) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078036255256814868423 : Int) * 1000353194777749529 * (107592655825000000000 : Int) = (5078036255256814868423 : Int) * 2500882986944373822500 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P01U / q11EdgeS000G024082Y) = N3.frac (5078036255256814868423) (107592655825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P01AtanArgument = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hInt10 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078036255256814868423 : Int) * 107592655825000000000 = (5078036255256814868423 : Int) * 107592655825000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P01U / q11EdgeS000G024082Y) = q11EdgeS000G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P01LogK : Int := 2
def q11EdgeS000G024082P01LogDown : Rat := ((566904117887 : Rat) / 549755813888)
def q11EdgeS000G024082P01LogUp : Rat := ((1133808235775 : Rat) / 1099511627776)
def q11EdgeS000G024082P01LogY : Rat := ((17148303999 : Rat) / 1116659931775)
theorem q11EdgeS000G024082P01LogK_exact : logRed q11EdgeS000G024082P01LogArgument = q11EdgeS000G024082P01LogK := by
  have hBridge1 : q11EdgeS000G024082P01LogArgument = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := rfl
  have hInt2 : (6254415714387813047119909886623261506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2316934941576292703906717532145299996398831 : Int) * 25798028389290132356846676228373122802506929 + (9556824510628813655120241363381007464252308 : Int) * 6254415714387813047119909886623261506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P01LogArgument.num = (25798028389290132356846676228373122802506929 : Int) ∧ q11EdgeS000G024082P01LogArgument.den = (6254415714387813047119909886623261506250000 : Nat) := N3.canonical hInt2 (-2316934941576292703906717532145299996398831) (9556824510628813655120241363381007464252308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25798028389290132356846676228373122802506929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25798028389290132356846676228373122802506929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25798028389290132356846676228373122802506929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6254415714387813047119909886623261506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6254415714387813047119909886623261506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6254415714387813047119909886623261506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25798028389290132356846676228373122802506929 : Int) * 1 * (25017662857551252188479639546493046025000000 : Int) = (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P01LogArgument / pow2z (2 : Int)) = N3.frac (25798028389290132356846676228373122802506929) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25798028389290132356846676228373122802506929 : Int) * 3 ≤ (4 : Int) * 25017662857551252188479639546493046025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22676566262334611683378529500852815692479213 rfl
  have hBridge42 : (q11EdgeS000G024082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt45 : (2 : Int) * 25017662857551252188479639546493046025000000 ≤ (25798028389290132356846676228373122802506929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27358759452767892693580749592133276357520787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25798028389290132356846676228373122802506929 : Int) - (Nat.log2 6254415714387813047119909886623261506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G024082P01LogDown_exact : rdn (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK) = q11EdgeS000G024082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogArgument = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := rfl
  have hInt10 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25798028389290132356846676228373122802506929 : Int) * 1 * (25017662857551252188479639546493046025000000 : Int) = (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK) = N3.frac (25798028389290132356846676228373122802506929) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25017662857551252188479639546493046025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133808235774 : Int) * 25017662857551252188479639546493046025000000 ≤ (25798028389290132356846676228373122802506929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10940115206319636785054606508102979958859904 rfl
  have hInt18 : (25798028389290132356846676228373122802506929 : Int) * 1099511627776 < ((1133808235774 : Int)+1) * 25017662857551252188479639546493046025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14077547651231615403425033038390066066140095 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK)) = N3.frac (1133808235774) 1099511627776 := root129_rdn_cert (1133808235774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P01LogDown = N3.frac (566904117887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133808235774 : Int) * 549755813888 = (566904117887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK)) = q11EdgeS000G024082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P01LogUp_exact : rup (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK) = q11EdgeS000G024082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogArgument = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := rfl
  have hInt10 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25798028389290132356846676228373122802506929 : Int) * 1 * (25017662857551252188479639546493046025000000 : Int) = (25798028389290132356846676228373122802506929 : Int) * 6254415714387813047119909886623261506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK) = N3.frac (25798028389290132356846676228373122802506929) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25017662857551252188479639546493046025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133808235775 : Int)-1) * 25017662857551252188479639546493046025000000 < (25798028389290132356846676228373122802506929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10940115206319636785054606508102979958859903 rfl
  have hInt18 : (25798028389290132356846676228373122802506929 : Int) * 1099511627776 ≤ (1133808235775 : Int) * 25017662857551252188479639546493046025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14077547651231615403425033038390066066140096 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK)) = N3.frac (1133808235775) 1099511627776 := root129_rup_cert (1133808235775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P01LogUp = N3.frac (1133808235775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133808235775 : Int) * 1099511627776 = (1133808235775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P01LogArgument / pow2z q11EdgeS000G024082P01LogK)) = q11EdgeS000G024082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P01LogY_exact : logCoordinate q11EdgeS000G024082P01LogDown = q11EdgeS000G024082P01LogY := by
  have hBridge1 : q11EdgeS000G024082P01LogDown = N3.frac (566904117887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566904117887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17148303999 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P01LogDown - (1 : Rat)) = N3.frac (17148303999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566904117887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116659931775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P01LogDown + (1 : Rat)) = N3.frac (1116659931775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17148303999 : Int) * 549755813888 * (1116659931775 : Int) = (17148303999 : Int) * 549755813888 * (1116659931775 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P01LogDown - (1 : Rat)) / (q11EdgeS000G024082P01LogDown + (1 : Rat))) = N3.frac (17148303999) (1116659931775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P01LogDown = ((q11EdgeS000G024082P01LogDown - (1 : Rat)) / (q11EdgeS000G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P01LogDown = N3.frac (17148303999) (1116659931775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt23 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17148303999 : Int) * 1116659931775 = (17148303999 : Int) * 1116659931775 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P01LogDown = q11EdgeS000G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P01LogH0 : Rat := ((232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132 : Rat) / 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125)
def q11EdgeS000G024082P01LogH1 : Rat := ((186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021 : Rat) / 558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375)
def q11EdgeS000G024082P01LogH2 : Rat := ((29862040702202205515619626219263754783828244968614973625324032980325777632 : Rat) / 149285051747710487395842289145083129727046110941603931319409523514892578125)
def q11EdgeS000G024082P01LogH3 : Rat := ((17106300037775848210459895588772034092777455518007 : Rat) / 119722136121578940054799153851915782041692592578125)
def q11EdgeS000G024082P01LogH4 : Rat := ((13718870014519603275684884 : Rat) / 123446010919943017810411875)
def q11EdgeS000G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P01LogP1 : Rat := ((294064330042119392001 : Rat) / 1246929403231747654650625)
def q11EdgeS000G024082P01LogP2 : Rat := ((86473830203120521579336891842533902784001 : Rat) / 1554832936643882338374014985089815351190812890625)
def q11EdgeS000G024082P01LogP3 : Rat := ((25428868944856625239631391645804867793619013400821763350176001 : Rat) / 1938766905814421914231718040845235451000598843397453653498824980712890625)
def q11EdgeS000G024082P01LogP4 : Rat := ((7477723309998118946383766082501190903943965224727092480864145102222448018461568001 : Rat) / 2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625)
def q11EdgeS000G024082P01LogP5 : Rat := ((2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001 : Rat) / 3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625)
def q11EdgeS000G024082P01LogP6 : Rat := ((646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001 : Rat) / 3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625)
theorem q11EdgeS000G024082P01LogH6_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 6 0 = q11EdgeS000G024082P01LogH6 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P01LogH5_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 5 1 = q11EdgeS000G024082P01LogH5 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246929403231747654650625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH6)) = q11EdgeS000G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 5 0 q11EdgeS000G024082P01LogH6 q11EdgeS000G024082P01LogH5 q11EdgeS000G024082P01LogH6_exact hBridge32
theorem q11EdgeS000G024082P01LogH4_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 4 2 = q11EdgeS000G024082P01LogH4 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH4 = N3.frac (13718870014519603275684884) (123446010919943017810411875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13716223435549224201156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (1 : Int) * (13716223435549224201156875 : Int) = (294064330042119392001 : Int) * 1246929403231747654650625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH5) = N3.frac (294064330042119392001) (13716223435549224201156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13716223435549224201156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123446010919943017810411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13716223435549224201156875 + (294064330042119392001 : Int) * 9) * (123446010919943017810411875 : Int) = (13718870014519603275684884 : Int) * 9 * 13716223435549224201156875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH5)) = N3.frac (13718870014519603275684884) (123446010919943017810411875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123446010919943017810411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123446010919943017810411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13718870014519603275684884 : Int) * 123446010919943017810411875 = (13718870014519603275684884 : Int) * 123446010919943017810411875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH5)) = q11EdgeS000G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 4 1 q11EdgeS000G024082P01LogH5 q11EdgeS000G024082P01LogH4 q11EdgeS000G024082P01LogH5_exact hBridge32
theorem q11EdgeS000G024082P01LogH3_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 3 3 = q11EdgeS000G024082P01LogH3 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH3 = N3.frac (17106300037775848210459895588772034092777455518007) (119722136121578940054799153851915782041692592578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH4 = N3.frac (13718870014519603275684884) (123446010919943017810411875) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123446010919943017810411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17103162303082705722114164835987968863098941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (13718870014519603275684884 : Int) * (17103162303082705722114164835987968863098941796875 : Int) = (448247813306069763675821826295032811216245876 : Int) * 1246929403231747654650625 * 123446010919943017810411875 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH4) = N3.frac (448247813306069763675821826295032811216245876) (17103162303082705722114164835987968863098941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17103162303082705722114164835987968863098941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119722136121578940054799153851915782041692592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17103162303082705722114164835987968863098941796875 + (448247813306069763675821826295032811216245876 : Int) * 7) * (119722136121578940054799153851915782041692592578125 : Int) = (17106300037775848210459895588772034092777455518007 : Int) * 7 * 17103162303082705722114164835987968863098941796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH4)) = N3.frac (17106300037775848210459895588772034092777455518007) (119722136121578940054799153851915782041692592578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119722136121578940054799153851915782041692592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119722136121578940054799153851915782041692592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17106300037775848210459895588772034092777455518007 : Int) * 119722136121578940054799153851915782041692592578125 = (17106300037775848210459895588772034092777455518007 : Int) * 119722136121578940054799153851915782041692592578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH4)) = q11EdgeS000G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 3 2 q11EdgeS000G024082P01LogH4 q11EdgeS000G024082P01LogH3 q11EdgeS000G024082P01LogH4_exact hBridge32
theorem q11EdgeS000G024082P01LogH2_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 2 4 = q11EdgeS000G024082P01LogH2 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH2 = N3.frac (29862040702202205515619626219263754783828244968614973625324032980325777632) (149285051747710487395842289145083129727046110941603931319409523514892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH3 = N3.frac (17106300037775848210459895588772034092777455518007) (119722136121578940054799153851915782041692592578125) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119722136121578940054799153851915782041692592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (17106300037775848210459895588772034092777455518007 : Int) * (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) = (5030352660108036451168390247128838419022780294187361442128277347262007 : Int) * 1246929403231747654650625 * 119722136121578940054799153851915782041692592578125 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH3) = N3.frac (5030352660108036451168390247128838419022780294187361442128277347262007) (149285051747710487395842289145083129727046110941603931319409523514892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149285051747710487395842289145083129727046110941603931319409523514892578125 + (5030352660108036451168390247128838419022780294187361442128277347262007 : Int) * 5) * (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) = (29862040702202205515619626219263754783828244968614973625324032980325777632 : Int) * 5 * 149285051747710487395842289145083129727046110941603931319409523514892578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH3)) = N3.frac (29862040702202205515619626219263754783828244968614973625324032980325777632) (149285051747710487395842289145083129727046110941603931319409523514892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29862040702202205515619626219263754783828244968614973625324032980325777632 : Int) * 149285051747710487395842289145083129727046110941603931319409523514892578125 = (29862040702202205515619626219263754783828244968614973625324032980325777632 : Int) * 149285051747710487395842289145083129727046110941603931319409523514892578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH3)) = q11EdgeS000G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 2 3 q11EdgeS000G024082P01LogH3 q11EdgeS000G024082P01LogH2 q11EdgeS000G024082P01LogH3_exact hBridge32
theorem q11EdgeS000G024082P01LogH1_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 1 5 = q11EdgeS000G024082P01LogH1 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH1 = N3.frac (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021) (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH2 = N3.frac (29862040702202205515619626219263754783828244968614973625324032980325777632) (149285051747710487395842289145083129727046110941603931319409523514892578125) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149285051747710487395842289145083129727046110941603931319409523514892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (29862040702202205515619626219263754783828244968614973625324032980325777632 : Int) * (186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125 : Int) = (8781360992783592087758861917097376508929015357122834112387532807420702026827660308767365521632 : Int) * 1246929403231747654650625 * 149285051747710487395842289145083129727046110941603931319409523514892578125 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH2) = N3.frac (8781360992783592087758861917097376508929015357122834112387532807420702026827660308767365521632) (186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125 + (8781360992783592087758861917097376508929015357122834112387532807420702026827660308767365521632 : Int) * 3) * (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 : Int) = (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021 : Int) * 3 * 186147920487193205282265742404369043061199730394126265781764137480770803605062119654357452392578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH2)) = N3.frac (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021) (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021 : Int) * 558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 = (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021 : Int) * 558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH2)) = q11EdgeS000G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 1 4 q11EdgeS000G024082P01LogH2 q11EdgeS000G024082P01LogH1 q11EdgeS000G024082P01LogH2_exact hBridge32
theorem q11EdgeS000G024082P01LogH0_exact : hsum (q11EdgeS000G024082P01LogY ^ 2) 0 6 = q11EdgeS000G024082P01LogH0 := by
  have hBridge1 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt2 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge6 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge8 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P01LogH0 = N3.frac (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132) (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P01LogH1 = N3.frac (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021) (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375) := rfl
  have hInt19 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (294064330042119392001 : Int) * (186174264570171556058529018990120335190726517440197634284101300079193065711142602635283754489143021 : Int) * (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) = (18249070127303927815779239432112114412505089036114919227129508564413918489674129352283172912580408944578729466684125007 : Int) * 1246929403231747654650625 * 558443761461579615846797227213107129183599191182378797345292412442312410815186358963072357177734375 := rfl
  have hBridge23 : ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH1) = N3.frac (18249070127303927815779239432112114412505089036114919227129508564413918489674129352283172912580408944578729466684125007) (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 + (18249070127303927815779239432112114412505089036114919227129508564413918489674129352283172912580408944578729466684125007 : Int) * 1) * (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) = (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132 : Int) * 1 * 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH1)) = N3.frac (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132) (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132 : Int) * 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 = (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132 : Int) * 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P01LogY ^ 2) * q11EdgeS000G024082P01LogH1)) = q11EdgeS000G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 0 5 q11EdgeS000G024082P01LogH1 q11EdgeS000G024082P01LogH0 q11EdgeS000G024082P01LogH1_exact hBridge32
theorem q11EdgeS000G024082P01LogP0_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P01LogP0 := by
  have hBridge1 : q11EdgeS000G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P01LogP1_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P01LogP1 := by
  have hBridge1 : q11EdgeS000G024082P01LogP1 = N3.frac (294064330042119392001) (1246929403231747654650625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (294064330042119392001 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP0 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294064330042119392001 : Int) * 1246929403231747654650625 = (294064330042119392001 : Int) * 1246929403231747654650625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP0 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 0 q11EdgeS000G024082P01LogP0 q11EdgeS000G024082P01LogP1 q11EdgeS000G024082P01LogP0_exact hBridge19
theorem q11EdgeS000G024082P01LogP2_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P01LogP2 := by
  have hBridge1 : q11EdgeS000G024082P01LogP2 = N3.frac (86473830203120521579336891842533902784001) (1554832936643882338374014985089815351190812890625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP1 = N3.frac (294064330042119392001) (1246929403231747654650625) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554832936643882338374014985089815351190812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (294064330042119392001 : Int) * (294064330042119392001 : Int) * (1554832936643882338374014985089815351190812890625 : Int) = (86473830203120521579336891842533902784001 : Int) * 1246929403231747654650625 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP1 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (86473830203120521579336891842533902784001) (1554832936643882338374014985089815351190812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554832936643882338374014985089815351190812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554832936643882338374014985089815351190812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86473830203120521579336891842533902784001 : Int) * 1554832936643882338374014985089815351190812890625 = (86473830203120521579336891842533902784001 : Int) * 1554832936643882338374014985089815351190812890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP1 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 1 q11EdgeS000G024082P01LogP1 q11EdgeS000G024082P01LogP2 q11EdgeS000G024082P01LogP1_exact hBridge19
theorem q11EdgeS000G024082P01LogP3_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P01LogP3 := by
  have hBridge1 : q11EdgeS000G024082P01LogP3 = N3.frac (25428868944856625239631391645804867793619013400821763350176001) (1938766905814421914231718040845235451000598843397453653498824980712890625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP2 = N3.frac (86473830203120521579336891842533902784001) (1554832936643882338374014985089815351190812890625) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (1554832936643882338374014985089815351190812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1938766905814421914231718040845235451000598843397453653498824980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86473830203120521579336891842533902784001 : Int) * (294064330042119392001 : Int) * (1938766905814421914231718040845235451000598843397453653498824980712890625 : Int) = (25428868944856625239631391645804867793619013400821763350176001 : Int) * 1554832936643882338374014985089815351190812890625 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP2 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (25428868944856625239631391645804867793619013400821763350176001) (1938766905814421914231718040845235451000598843397453653498824980712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1938766905814421914231718040845235451000598843397453653498824980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1938766905814421914231718040845235451000598843397453653498824980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25428868944856625239631391645804867793619013400821763350176001 : Int) * 1938766905814421914231718040845235451000598843397453653498824980712890625 = (25428868944856625239631391645804867793619013400821763350176001 : Int) * 1938766905814421914231718040845235451000598843397453653498824980712890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP2 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 2 q11EdgeS000G024082P01LogP2 q11EdgeS000G024082P01LogP3 q11EdgeS000G024082P01LogP2_exact hBridge19
theorem q11EdgeS000G024082P01LogP4_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P01LogP4 := by
  have hBridge1 : q11EdgeS000G024082P01LogP4 = N3.frac (7477723309998118946383766082501190903943965224727092480864145102222448018461568001) (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP3 = N3.frac (25428868944856625239631391645804867793619013400821763350176001) (1938766905814421914231718040845235451000598843397453653498824980712890625) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (1938766905814421914231718040845235451000598843397453653498824980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25428868944856625239631391645804867793619013400821763350176001 : Int) * (294064330042119392001 : Int) * (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 : Int) = (7477723309998118946383766082501190903943965224727092480864145102222448018461568001 : Int) * 1938766905814421914231718040845235451000598843397453653498824980712890625 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP3 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (7477723309998118946383766082501190903943965224727092480864145102222448018461568001) (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7477723309998118946383766082501190903943965224727092480864145102222448018461568001 : Int) * 2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 = (7477723309998118946383766082501190903943965224727092480864145102222448018461568001 : Int) * 2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP3 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 3 q11EdgeS000G024082P01LogP3 q11EdgeS000G024082P01LogP4 q11EdgeS000G024082P01LogP3_exact hBridge19
theorem q11EdgeS000G024082P01LogP5_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P01LogP5 := by
  have hBridge1 : q11EdgeS000G024082P01LogP5 = N3.frac (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001) (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP4 = N3.frac (7477723309998118946383766082501190903943965224727092480864145102222448018461568001) (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7477723309998118946383766082501190903943965224727092480864145102222448018461568001 : Int) * (294064330042119392001 : Int) * (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 : Int) = (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001 : Int) * 2417505460872639029639814836420377182612983511612029425737196590659361085780027527978668212890625 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP4 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001) (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001 : Int) * 3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 = (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001 : Int) * 3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP4 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 4 q11EdgeS000G024082P01LogP4 q11EdgeS000G024082P01LogP5 q11EdgeS000G024082P01LogP4_exact hBridge19
theorem q11EdgeS000G024082P01LogP6_exact : (q11EdgeS000G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P01LogP6 := by
  have hBridge1 : q11EdgeS000G024082P01LogP6 = N3.frac (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001) (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625) := rfl
  have hBridge2 : q11EdgeS000G024082P01LogP5 = N3.frac (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001) (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625) := rfl
  have hBridge3 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hInt4 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge8 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge10 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge9.trans hBridge8
  have hInt11 : (3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2198931695394936308597474110402800372381932257585223291471945116954322206294980129354932797587236960001 : Int) * (294064330042119392001 : Int) * (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 : Int) = (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001 : Int) * 3014458641635410864925585997396327899344650207994927842647257354520651670595490291352167497534890066319770908355712890625 * 1246929403231747654650625 := rfl
  have hBridge15 : (q11EdgeS000G024082P01LogP5 * (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001) (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001 : Int) * 3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 = (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001 : Int) * 3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 := rfl
  have hBridge19 : (q11EdgeS000G024082P01LogP5 * (q11EdgeS000G024082P01LogY ^ 2)) = q11EdgeS000G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01LogY ^ 2) 5 q11EdgeS000G024082P01LogP5 q11EdgeS000G024082P01LogP6 q11EdgeS000G024082P01LogP5_exact hBridge19
def q11EdgeS000G024082P01LogPositive : QI := ⟨((194752418381 : Rat) / 137438953472), ((779009673525 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P01LogPositive_exact : logPos q11EdgeS000G024082P01LogArgument q11EdgeS000G024082P01LogK = q11EdgeS000G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P01LogArgument q11EdgeS000G024082P01LogK q11EdgeS000G024082P01LogDown q11EdgeS000G024082P01LogUp q11EdgeS000G024082P01LogY q11EdgeS000G024082P01LogH0 q11EdgeS000G024082P01LogP6 q11EdgeS000G024082P01LogPositive
    q11EdgeS000G024082P01LogDown_exact q11EdgeS000G024082P01LogUp_exact q11EdgeS000G024082P01LogY_exact q11EdgeS000G024082P01LogH0_exact q11EdgeS000G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01LogDown = N3.frac (566904117887) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082P01LogUp = N3.frac (1133808235775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P01LogY = N3.frac (17148303999) (1116659931775) := rfl
  have hBridge7 : q11EdgeS000G024082P01LogH0 = N3.frac (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132) (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125) := rfl
  have hBridge8 : q11EdgeS000G024082P01LogP6 = N3.frac (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001) (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566904117887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566904117886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116659931775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116659931774 rfl
  have hInt15 : (0 : Int) * 1116659931775 ≤ (17148303999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17148303999 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17148303999 : Int) * (232131564476053940527085901038949360363950571104645558803065945806654592554342426563469180483099115515566938672856576703132 : Int) * (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) = (3980662635398842128080335324602733571087625673912127283500205411936972230311345858253702374991581314508959481195934187031768711424868 : Int) * 1116659931775 * 232113315405926636599270121799517248249538066015609443883838816298090178635852752434116897310186535106622359943389892578125 := rfl
  have hBridge21 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0) = N3.frac (3980662635398842128080335324602733571087625673912127283500205411936972230311345858253702374991581314508959481195934187031768711424868) (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3980662635398842128080335324602733571087625673912127283500205411936972230311345858253702374991581314508959481195934187031768711424868 : Int) * (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) = (7961325270797684256160670649205467142175251347824254567000410823873944460622691716507404749983162629017918962391868374063537422849736 : Int) * 1 * 259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) = N3.frac (7961325270797684256160670649205467142175251347824254567000410823873944460622691716507404749983162629017918962391868374063537422849736) (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4197320463281305861366580592831482769124820163389168108192847779313675535793014036460369182170210685859236709361328516730043395651676176057755947113037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17148303999 : Int) * (646627375814693697042152312860190440202747714324689483954151180092566736873212002320269103224322554958519284842757676352001 : Int) * (4197320463281305861366580592831482769124820163389168108192847779313675535793014036460369182170210685859236709361328516730043395651676176057755947113037109375 : Int) = (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 1116659931775 * 3758817115081227533701689932145217335386127263542797864524772165669278507853366498984738931639016618246507879953905957574621954023838043212890625 := rfl
  have hBridge31 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) = N3.frac (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999) (4197320463281305861366580592831482769124820163389168108192847779313675535793014036460369182170210685859236709361328516730043395651676176057755947113037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116659931775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17148303999 : Int) * (17148303999 : Int) * (1246929403231747654650625 : Int) = (294064330042119392001 : Int) * 1116659931775 * 1116659931775 := rfl
  have hBridge36 : (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) = N3.frac (294064330042119392001) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082P01LogY ^ 2) = (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogY) := pow_two q11EdgeS000G024082P01LogY
  have hBridge38 : (q11EdgeS000G024082P01LogY ^ 2) = N3.frac (294064330042119392001) (1246929403231747654650625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246929403231747654650625 - (294064330042119392001 : Int) * 1) * (1246929403231747654650625 : Int) = (1246635338901705535258624 : Int) * 1 * 1246929403231747654650625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2)) = N3.frac (1246635338901705535258624) (1246929403231747654650625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4197320463281305861366580592831482769124820163389168108192847779313675535793014036460369182170210685859236709361328516730043395651676176057755947113037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246929403231747654650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4196330605935085677418308277272502404710658065292107178334834346399840643791149686666377476610918050505573175429224701478556730796277760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246635338901705535258624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 1246929403231747654650625 * (4196330605935085677418308277272502404710658065292107178334834346399840643791149686666377476610918050505573175429224701478556730796277760000000000000000000000 : Int) = (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 4197320463281305861366580592831482769124820163389168108192847779313675535793014036460369182170210685859236709361328516730043395651676176057755947113037109375 * (1246635338901705535258624 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))) = N3.frac (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999) (4196330605935085677418308277272502404710658065292107178334834346399840643791149686666377476610918050505573175429224701478556730796277760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4196330605935085677418308277272502404710658065292107178334834346399840643791149686666377476610918050505573175429224701478556730796277760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * (2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 : Int) = (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 1 * 4196330605935085677418308277272502404710658065292107178334834346399840643791149686666377476610918050505573175429224701478556730796277760000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2)))) = N3.frac (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999) (2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G024082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G024082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G024082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G024082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133808235775 : Int) * 549755813888 - (566904117887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133808235774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566904117887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133808235774 : Int) = (1 : Int) * 1099511627776 * (566904117887 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) / q11EdgeS000G024082P01LogDown) = N3.frac (1) (1133808235774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7961325270797684256160670649205467142175251347824254567000410823873944460622691716507404749983162629017918962391868374063537422849736 : Int) * 2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 - (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875) * (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Int) = (4962434713533791853483532072101355873438512441091687547909207237352949663145094980198731331062727605460497992562623866486500514450136280424746091048968757709 : Int) * 259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 * 2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) = N3.frac (4962434713533791853483532072101355873438512441091687547909207237352949663145094980198731331062727605460497992562623866486500514450136280424746091048968757709) (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4962434713533791853483532072101355873438512441091687547909207237352949663145094980198731331062727605460497992562623866486500514450136280424746091048968757709 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000) * (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Int) = (228930388785034780427110912666679302353275542954537766132822383275833959657693953534150173707593195332365595296587945590430402941447388499415788370909795033549 : Int) * 161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogK : Rat) * L2.lo)) = N3.frac (228930388785034780427110912666679302353275542954537766132822383275833959657693953534150173707593195332365595296587945590430402941447388499415788370909795033549) (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7961325270797684256160670649205467142175251347824254567000410823873944460622691716507404749983162629017918962391868374063537422849736 : Int) * 2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 + (11088562814545987807948034978187502853630349000342182262124217014231931364097282135363467941577794263261073531387681547574966479951999 : Int) * 259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875) * (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) = (992486942706758370697047942154959191112187287695665684669733262219800471842692421923784609698559717381868793325125369360608543954793996676614527177376273111 : Int) * 259191638945251094455596192223444870658264914972255887692373143632522136938308897102026939732767577304684566805075250308513641357421875 * 2098165302967542838709154138636251202355329032646053589167417173199920321895574843333188738305459025252786587714612350739278365398138880000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) = N3.frac (992486942706758370697047942154959191112187287695665684669733262219800471842692421923784609698559717381868793325125369360608543954793996676614527177376273111) (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133808235774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((992486942706758370697047942154959191112187287695665684669733262219800471842692421923784609698559717381868793325125369360608543954793996676614527177376273111 : Int) * 1133808235774 + (1 : Int) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000) * (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) = (992486942735256792781310172815951000898602013940432348398630792715344575792270488359524008933095010347326706261900333636415914371282444676614527177376273111 : Int) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 * 1133808235774 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) / q11EdgeS000G024082P01LogDown)) = N3.frac (992486942735256792781310172815951000898602013940432348398630792715344575792270488359524008933095010347326706261900333636415914371282444676614527177376273111) (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((992486942735256792781310172815951000898602013940432348398630792715344575792270488359524008933095010347326706261900333636415914371282444676614527177376273111 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000) * (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Int) = (45786077757035454507571409783062940616298250064099644602413810134617045025248398648084370030153572260903008380206772816402982226672342948877592756803804205783 : Int) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) / q11EdgeS000G024082P01LogDown)) + ((q11EdgeS000G024082P01LogK : Rat) * L2.hi)) = N3.frac (45786077757035454507571409783062940616298250064099644602413810134617045025248398648084370030153572260903008380206772816402982226672342948877592756803804205783) (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558019347048 : Int) * 161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 ≤ (228930388785034780427110912666679302353275542954537766132822383275833959657693953534150173707593195332365595296587945590430402941447388499415788370909795033549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150091722886901417133736151354150886661082177341359695491698766357143493870965222962748580744008126202513433295847147877672279811219476253359983399981520257024 rfl
  have hInt114 : (228930388785034780427110912666679302353275542954537766132822383275833959657693953534150173707593195332365595296587945590430402941447388499415788370909795033549 : Int) * 1099511627776 < ((1558019347048 : Int)+1) * 161558728328500798580604868674991342581360335513746126365891122336393864785959262936655532849520344944464567254025151006924434135656693760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11467005441599381446868717320840455920278158172386430874192355979250370914994039973906952105512218741951133958178003129252154324437217506640016600018479742975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogK : Rat) * L2.lo))) = N3.frac (1558019347048) 1099511627776 := root129_rdn_cert (1558019347048 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558019347050 : Int)-1) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 < (45786077757035454507571409783062940616298250064099644602413810134617045025248398648084370030153572260903008380206772816402982226672342948877592756803804205783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29040945438024589438583799219533544415635423755354782340163153483980819556331568429092799203520659769995341056664631285375059363847421357778061369661202628607 rfl
  have hInt118 : (45786077757035454507571409783062940616298250064099644602413810134617045025248398648084370030153572260903008380206772816402982226672342948877592756803804205783 : Int) * 1099511627776 ≤ (1558019347050 : Int) * 32311745665700159716120973734998268516272067102749225273178224467278772957191852587331106569904068988892913450805030201384886827131338752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3270800227675570277537174515464724100636643347394442933015070983297953400860284158238307366383409218897572394140398916009827463283917394221938630338797371392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) / q11EdgeS000G024082P01LogDown)) + ((q11EdgeS000G024082P01LogK : Rat) * L2.hi))) = N3.frac (1558019347050) 1099511627776 := root129_rup_cert (1558019347050 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082P01LogPositive.lo = N3.frac (194752418381) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G024082P01LogPositive.hi = N3.frac (779009673525) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558019347048 : Int) * 137438953472 = (194752418381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogK : Rat) * L2.lo))) = q11EdgeS000G024082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558019347050 : Int) * 549755813888 = (779009673525 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P01LogY * q11EdgeS000G024082P01LogP6) / ((1 : Rat) - (q11EdgeS000G024082P01LogY ^ 2))))) + ((q11EdgeS000G024082P01LogUp - q11EdgeS000G024082P01LogDown) / q11EdgeS000G024082P01LogDown)) + ((q11EdgeS000G024082P01LogK : Rat) * L2.hi))) = q11EdgeS000G024082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082P01LogValue : QI := ⟨((194752418381 : Rat) / 137438953472), ((779009673525 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P01LogValue_exact : logI q11EdgeS000G024082P01LogArgument = q11EdgeS000G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P01LogArgument q11EdgeS000G024082P01LogK q11EdgeS000G024082P01LogPositive q11EdgeS000G024082P01LogValue q11EdgeS000G024082P01LogK_exact q11EdgeS000G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01LogArgument = N3.frac (25798028389290132356846676228373122802506929) (6254415714387813047119909886623261506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6254415714387813047119909886623261506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254415714387813047119909886623261506249999 rfl
  have hInt7 : (0 : Int) * 6254415714387813047119909886623261506250000 < (25798028389290132356846676228373122802506929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25798028389290132356846676228373122802506928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P01LogPositive.lo = N3.frac (194752418381) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G024082P01LogPositive.hi = N3.frac (779009673525) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082P01LogValue.lo = N3.frac (194752418381) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G024082P01LogValue.hi = N3.frac (779009673525) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194752418381 : Int) * 137438953472 = (194752418381 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G024082P01LogPositive.lo = q11EdgeS000G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779009673525 : Int) * 549755813888 = (779009673525 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082P01LogPositive.hi = q11EdgeS000G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P01AtanMagnitude : Rat := ((5078036255256814868423 : Rat) / 107592655825000000000)
def q11EdgeS000G024082P01AtanReduced : Rat := ((107592655825000000000 : Rat) / 5078036255256814868423)
def q11EdgeS000G024082P01AtanRatio : Rat := ((107592655825000000000 : Rat) / 5078036255256814868423)
def q11EdgeS000G024082P01AtanDown : Rat := ((23296284271 : Rat) / 1099511627776)
def q11EdgeS000G024082P01AtanUp : Rat := ((1456017767 : Rat) / 68719476736)
def q11EdgeS000G024082P01AtanIndex : Nat := 0
theorem q11EdgeS000G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P01AtanArgument = q11EdgeS000G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P01AtanArgument = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt5 : (0 : Int) * 107592655825000000000 ≤ (5078036255256814868423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078036255256814868423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P01AtanMagnitude = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hInt8 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078036255256814868423 : Int) * 107592655825000000000 = (5078036255256814868423 : Int) * 107592655825000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P01AtanArgument = q11EdgeS000G024082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P01AtanMagnitude = q11EdgeS000G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P01AtanMagnitude = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt5 : (1 : Int) * 107592655825000000000 < (5078036255256814868423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4970443599431814868422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 107592655825000000000 * (5078036255256814868423 : Int) = (107592655825000000000 : Int) * 1 * (5078036255256814868423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P01AtanMagnitude) = N3.frac (107592655825000000000) (5078036255256814868423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P01AtanReduced = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hInt14 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (107592655825000000000 : Int) * 5078036255256814868423 = (107592655825000000000 : Int) * 5078036255256814868423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P01AtanMagnitude) = q11EdgeS000G024082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P01AtanIndex_exact : atIdx q11EdgeS000G024082P01AtanReduced = q11EdgeS000G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P01AtanReduced = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078036255256814868423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078036255256814868422 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (107592655825000000000 : Int) * 8 < (1 : Int) * 5078036255256814868423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4217295008656814868422 rfl
  have hBridge13 : q11EdgeS000G024082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P01AtanIndex]
theorem q11EdgeS000G024082P01AtanRatio_exact : (q11EdgeS000G024082P01AtanReduced - (q11EdgeS000G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P01AtanReduced * ((q11EdgeS000G024082P01AtanIndex : Rat) / 4)) = q11EdgeS000G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P01AtanReduced = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((107592655825000000000 : Int) * 1 - (0 : Int) * 5078036255256814868423) * (5078036255256814868423 : Int) = (107592655825000000000 : Int) * 5078036255256814868423 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P01AtanReduced - ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (107592655825000000000) (5078036255256814868423) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107592655825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078036255256814868423 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P01AtanReduced * ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P01AtanReduced * ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (107592655825000000000 : Int) * 1 * (5078036255256814868423 : Int) = (107592655825000000000 : Int) * 5078036255256814868423 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P01AtanReduced - ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P01AtanReduced * ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (107592655825000000000) (5078036255256814868423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P01AtanRatio = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hInt35 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078036255256814868423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (107592655825000000000 : Int) * 5078036255256814868423 = (107592655825000000000 : Int) * 5078036255256814868423 := rfl
  have hBridge38 : ((q11EdgeS000G024082P01AtanReduced - ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P01AtanReduced * ((q11EdgeS000G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P01AtanDown_exact : rdn q11EdgeS000G024082P01AtanRatio = q11EdgeS000G024082P01AtanDown := by
  have hBridge1 : q11EdgeS000G024082P01AtanRatio = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hInt2 : 0 < (5078036255256814868423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23296284271 : Int) * 5078036255256814868423 ≤ (107592655825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1981600910398330525367 rfl
  have hInt4 : (107592655825000000000 : Int) * 1099511627776 < ((23296284271 : Int)+1) * 5078036255256814868423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3096435344858484343055 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P01AtanRatio) = N3.frac (23296284271) 1099511627776 := root129_rdn_cert (23296284271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23296284271 : Int) * 1099511627776 = (23296284271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P01AtanRatio) = q11EdgeS000G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P01AtanUp_exact : rup q11EdgeS000G024082P01AtanRatio = q11EdgeS000G024082P01AtanUp := by
  have hBridge1 : q11EdgeS000G024082P01AtanRatio = N3.frac (107592655825000000000) (5078036255256814868423) := rfl
  have hInt2 : 0 < (5078036255256814868423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23296284272 : Int)-1) * 5078036255256814868423 < (107592655825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981600910398330525366 rfl
  have hInt4 : (107592655825000000000 : Int) * 1099511627776 ≤ (23296284272 : Int) * 5078036255256814868423 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3096435344858484343056 rfl
  have hBridge5 : (rup q11EdgeS000G024082P01AtanRatio) = N3.frac (23296284272) 1099511627776 := root129_rup_cert (23296284272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P01AtanUp = N3.frac (1456017767) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23296284272 : Int) * 68719476736 = (1456017767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P01AtanRatio) = q11EdgeS000G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P01AtanH0 : Rat := ((8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G024082P01AtanH1 : Rat := ((2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G024082P01AtanH2 : Rat := ((1224032528049001161451240375492168422179628856339592128029489843361700528293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G024082P01AtanH3 : Rat := ((144638160611092721982885528560524120699344967402495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G024082P01AtanH4 : Rat := ((13293299564013403743754967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P01AtanP1 : Rat := ((542716860835242001441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082P01AtanP2 : Rat := ((294541591034859433421979191491167446076481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082P01AtanP3 : Rat := ((159852687671856570251728097362898301489384783104244433198209121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082P01AtanP4 : Rat := ((86754748849346386964151830959905643913974324250649768913570613099034870880901343361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082P01AtanP5 : Rat := ((47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082P01AtanP6 : Rat := ((25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082P01AtanH6_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 6 0 = q11EdgeS000G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P01AtanH5_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 5 1 = q11EdgeS000G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-542716860835242001441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH6)) = q11EdgeS000G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 5 0 q11EdgeS000G024082P01AtanH6 q11EdgeS000G024082P01AtanH5 q11EdgeS000G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_018198896f4c4d88 : q11EdgeS000G024082P01AtanH4 = N3.frac (13293299564013403743754967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanH4_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 4 2 = q11EdgeS000G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH4 = N3.frac (13293299564013403743754967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_018198896f4c4d88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-542716860835242001441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-542716860835242001441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH5) = N3.frac (-542716860835242001441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-542716860835242001441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293299564013403743754967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH5)) = N3.frac (13293299564013403743754967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293299564013403743754967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293299564013403743754967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH5)) = q11EdgeS000G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 4 1 q11EdgeS000G024082P01AtanH5 q11EdgeS000G024082P01AtanH4 q11EdgeS000G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c39e0193e6388c7 : q11EdgeS000G024082P01AtanH3 = N3.frac (144638160611092721982885528560524120699344967402495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanH3_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 3 3 = q11EdgeS000G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH3 = N3.frac (144638160611092721982885528560524120699344967402495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c39e0193e6388c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH4 = N3.frac (13293299564013403743754967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_018198896f4c4d88
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-542716860835242001441 : Int) * (13293299564013403743754967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7214497809523845611324268341128320941764907447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH4) = N3.frac (-7214497809523845611324268341128320941764907447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7214497809523845611324268341128320941764907447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144638160611092721982885528560524120699344967402495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH4)) = N3.frac (144638160611092721982885528560524120699344967402495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144638160611092721982885528560524120699344967402495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144638160611092721982885528560524120699344967402495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH4)) = q11EdgeS000G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 3 2 q11EdgeS000G024082P01AtanH4 q11EdgeS000G024082P01AtanH3 q11EdgeS000G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_463774771e2e44cd : q11EdgeS000G024082P01AtanH2 = N3.frac (1224032528049001161451240375492168422179628856339592128029489843361700528293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanH2_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 2 4 = q11EdgeS000G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH2 = N3.frac (1224032528049001161451240375492168422179628856339592128029489843361700528293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_463774771e2e44cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH3 = N3.frac (144638160611092721982885528560524120699344967402495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c39e0193e6388c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-542716860835242001441 : Int) * (144638160611092721982885528560524120699344967402495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-78497568483835789996958504534821857763496839042361989756650826816995295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH3) = N3.frac (-78497568483835789996958504534821857763496839042361989756650826816995295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-78497568483835789996958504534821857763496839042361989756650826816995295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224032528049001161451240375492168422179628856339592128029489843361700528293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH3)) = N3.frac (1224032528049001161451240375492168422179628856339592128029489843361700528293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224032528049001161451240375492168422179628856339592128029489843361700528293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224032528049001161451240375492168422179628856339592128029489843361700528293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH3)) = q11EdgeS000G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 2 3 q11EdgeS000G024082P01AtanH3 q11EdgeS000G024082P01AtanH2 q11EdgeS000G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bfc02b5b386baa8 : q11EdgeS000G024082P01AtanH1 = N3.frac (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanH1_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 1 5 = q11EdgeS000G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH1 = N3.frac (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bfc02b5b386baa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH2 = N3.frac (1224032528049001161451240375492168422179628856339592128029489843361700528293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_463774771e2e44cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-542716860835242001441 : Int) * (1224032528049001161451240375492168422179628856339592128029489843361700528293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-664303091182979215035704920703798188034549647240386794992521505376113367215126456916712367270213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH2) = N3.frac (-664303091182979215035704920703798188034549647240386794992521505376113367215126456916712367270213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-664303091182979215035704920703798188034549647240386794992521505376113367215126456916712367270213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH2)) = N3.frac (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH2)) = q11EdgeS000G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 1 4 q11EdgeS000G024082P01AtanH2 q11EdgeS000G024082P01AtanH1 q11EdgeS000G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff26fb48c346c267 : q11EdgeS000G024082P01AtanH0 = N3.frac (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanH0_exact : hsum (-q11EdgeS000G024082P01AtanDown ^ 2) 0 6 = q11EdgeS000G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge8 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (-542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P01AtanH0 = N3.frac (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff26fb48c346c267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P01AtanH1 = N3.frac (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bfc02b5b386baa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-542716860835242001441 : Int) * (2466400723397468165951214365705128894178089173674693562493840535529287669909424708819604498044475067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1338557258164043931541033522023555055719588005948910645807895804572887222380136966065181304603958754275243145593302571547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH1) = N3.frac (-1338557258164043931541033522023555055719588005948910645807895804572887222380136966065181304603958754275243145593302571547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1338557258164043931541033522023555055719588005948910645807895804572887222380136966065181304603958754275243145593302571547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH1)) = N3.frac (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P01AtanDown ^ 2)) * q11EdgeS000G024082P01AtanH1)) = q11EdgeS000G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P01AtanDown ^ 2) 0 5 q11EdgeS000G024082P01AtanH1 q11EdgeS000G024082P01AtanH0 q11EdgeS000G024082P01AtanH1_exact hBridge33
theorem q11EdgeS000G024082P01AtanP0_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09b7bf91f187c635 : q11EdgeS000G024082P01AtanP1 = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP1_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP1 = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09b7bf91f187c635
  have hBridge2 : q11EdgeS000G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP0 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542716860835242001441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (542716860835242001441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP0 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 0 q11EdgeS000G024082P01AtanP0 q11EdgeS000G024082P01AtanP1 q11EdgeS000G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e51c0174f24188e8 : q11EdgeS000G024082P01AtanP2 = N3.frac (294541591034859433421979191491167446076481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP2_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP2 = N3.frac (294541591034859433421979191491167446076481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e51c0174f24188e8
  have hBridge2 : q11EdgeS000G024082P01AtanP1 = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09b7bf91f187c635
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542716860835242001441 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (294541591034859433421979191491167446076481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP1 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (294541591034859433421979191491167446076481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294541591034859433421979191491167446076481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (294541591034859433421979191491167446076481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP1 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 1 q11EdgeS000G024082P01AtanP1 q11EdgeS000G024082P01AtanP2 q11EdgeS000G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18404bce07f1ddfc : q11EdgeS000G024082P01AtanP3 = N3.frac (159852687671856570251728097362898301489384783104244433198209121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP3_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP3 = N3.frac (159852687671856570251728097362898301489384783104244433198209121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18404bce07f1ddfc
  have hBridge2 : q11EdgeS000G024082P01AtanP2 = N3.frac (294541591034859433421979191491167446076481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e51c0174f24188e8
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294541591034859433421979191491167446076481 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (159852687671856570251728097362898301489384783104244433198209121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP2 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (159852687671856570251728097362898301489384783104244433198209121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159852687671856570251728097362898301489384783104244433198209121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (159852687671856570251728097362898301489384783104244433198209121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP2 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 2 q11EdgeS000G024082P01AtanP2 q11EdgeS000G024082P01AtanP3 q11EdgeS000G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4279db16440ee087 : q11EdgeS000G024082P01AtanP4 = N3.frac (86754748849346386964151830959905643913974324250649768913570613099034870880901343361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP4_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP4 = N3.frac (86754748849346386964151830959905643913974324250649768913570613099034870880901343361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4279db16440ee087
  have hBridge2 : q11EdgeS000G024082P01AtanP3 = N3.frac (159852687671856570251728097362898301489384783104244433198209121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18404bce07f1ddfc
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159852687671856570251728097362898301489384783104244433198209121 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (86754748849346386964151830959905643913974324250649768913570613099034870880901343361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP3 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (86754748849346386964151830959905643913974324250649768913570613099034870880901343361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86754748849346386964151830959905643913974324250649768913570613099034870880901343361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (86754748849346386964151830959905643913974324250649768913570613099034870880901343361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP3 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 3 q11EdgeS000G024082P01AtanP3 q11EdgeS000G024082P01AtanP4 q11EdgeS000G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_048057b94a76a0e8 : q11EdgeS000G024082P01AtanP5 = N3.frac (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP5_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP5 = N3.frac (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_048057b94a76a0e8
  have hBridge2 : q11EdgeS000G024082P01AtanP4 = N3.frac (86754748849346386964151830959905643913974324250649768913570613099034870880901343361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4279db16440ee087
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86754748849346386964151830959905643913974324250649768913570613099034870880901343361 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP4 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP4 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 4 q11EdgeS000G024082P01AtanP4 q11EdgeS000G024082P01AtanP5 q11EdgeS000G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5cbbde58468d7817 : q11EdgeS000G024082P01AtanP6 = N3.frac (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanP6_exact : (q11EdgeS000G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P01AtanP6 = N3.frac (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cbbde58468d7817
  have hBridge2 : q11EdgeS000G024082P01AtanP5 = N3.frac (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_048057b94a76a0e8
  have hBridge3 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23296284271 : Int) * (23296284271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (542716860835242001441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P01AtanDown ^ 2) = (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanDown) := pow_two q11EdgeS000G024082P01AtanDown
  have hBridge10 : (q11EdgeS000G024082P01AtanDown ^ 2) = N3.frac (542716860835242001441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47083264958067094248968782294431024171226553625154270960296870061477937185507548138678815230907197783201 : Int) * (542716860835242001441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P01AtanP5 * (q11EdgeS000G024082P01AtanDown ^ 2)) = N3.frac (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P01AtanP5 * (q11EdgeS000G024082P01AtanDown ^ 2)) = q11EdgeS000G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P01AtanDown ^ 2) 5 q11EdgeS000G024082P01AtanP5 q11EdgeS000G024082P01AtanP6 q11EdgeS000G024082P01AtanP5_exact hBridge19
def q11EdgeS000G024082P01AtanSeries : QI := ⟨((251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Rat) / (3465 * 2 ^ 520)), ((251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G024082P01AtanShifted : QI := ⟨((251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Rat) / (3465 * 2 ^ 520)), ((251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G024082P01AtanPositive : QI := ⟨((351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Rat) / (66089630126953125 * 2 ^ 520)), ((351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G024082P01AtanValue : QI := ⟨((1703816027061 : Rat) / 1099511627776), ((1703816027063 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cf1bb631a75ead68 : q11EdgeS000G024082P01AtanSeries.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dc83ac231099591 : q11EdgeS000G024082P01AtanSeries.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanSeries_exact : atser q11EdgeS000G024082P01AtanRatio = q11EdgeS000G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P01AtanRatio q11EdgeS000G024082P01AtanDown q11EdgeS000G024082P01AtanUp q11EdgeS000G024082P01AtanH0 q11EdgeS000G024082P01AtanP6 q11EdgeS000G024082P01AtanSeries
    q11EdgeS000G024082P01AtanDown_exact q11EdgeS000G024082P01AtanUp_exact q11EdgeS000G024082P01AtanH0_exact q11EdgeS000G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01AtanDown = N3.frac (23296284271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082P01AtanUp = N3.frac (1456017767) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G024082P01AtanH0 = N3.frac (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff26fb48c346c267
  have hBridge7 : q11EdgeS000G024082P01AtanP6 = N3.frac (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cbbde58468d7817
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23296284271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23296284271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23296284271 : Int) * (8946157270312974219226218897468412589496710984147310561312426774608771123065974602425655967811073627171129247739976761976293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (208412222902284436550588269091896341928030607906223921376454868986157576892920869425774287569774396840289696519432882937933825490787403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) = N3.frac (208412222902284436550588269091896341928030607906223921376454868986157576892920869425774287569774396840289696519432882937933825490787403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23296284271 : Int) * (25552881755916125518077256504129067398721350309164057884880069346860895826272639001410014157400877191227369907433641647592641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (595287197329071696102044916859974439394731078719259628862065088246664730662564828526209259636945373551592836759245071891062967543649711 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) = N3.frac (595287197329071696102044916859974439394731078719259628862065088246664730662564828526209259636945373551592836759245071891062967543649711) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (595287197329071696102044916859974439394731078719259628862065088246664730662564828526209259636945373551592836759245071891062967543649711 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45791322871467053546311147450767264568825467593789202220158852942051133127889602194323789202841951811660987443018851683927920580280747 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat)) = N3.frac (45791322871467053546311147450767264568825467593789202220158852942051133127889602194323789202841951811660987443018851683927920580280747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((208412222902284436550588269091896341928030607906223921376454868986157576892920869425774287569774396840289696519432882937933825490787403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (45791322871467053546311147450767264568825467593789202220158852942051133127889602194323789202841951811660987443018851683927920580280747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) - ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat))) = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((208412222902284436550588269091896341928030607906223921376454868986157576892920869425774287569774396840289696519432882937933825490787403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (45791322871467053546311147450767264568825467593789202220158852942051133127889602194323789202841951811660987443018851683927920580280747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (251954917389851001989142800947849896080576610093102549060642510874277710969202330278896700928179962384046053686773165339838305988631294417384030510088079889283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) + ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat))) = N3.frac (251954917389851001989142800947849896080576610093102549060642510874277710969202330278896700928179962384046053686773165339838305988631294417384030510088079889283) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1456017767 : Int) * 1099511627776 - (23296284271 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082P01AtanUp - q11EdgeS000G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((251954917389851001989142800947849896080576610093102549060642510874277710969202330278896700928179962384046053686773165339838305988631294417384030510088079889283 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) + ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P01AtanUp - q11EdgeS000G024082P01AtanDown)) = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P01AtanSeries.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf1bb631a75ead68
  have hBridge52 : q11EdgeS000G024082P01AtanSeries.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dc83ac231099591
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) - ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat))) = q11EdgeS000G024082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanH0) + ((q11EdgeS000G024082P01AtanDown * q11EdgeS000G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P01AtanUp - q11EdgeS000G024082P01AtanDown)) = q11EdgeS000G024082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f18c3e800922a395 : q11EdgeS000G024082P01AtanShifted.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69c8b5a1bc734b74 : q11EdgeS000G024082P01AtanShifted.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanShifted_exact : atanS q11EdgeS000G024082P01AtanReduced = q11EdgeS000G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P01AtanReduced q11EdgeS000G024082P01AtanRatio q11EdgeS000G024082P01AtanIndex q11EdgeS000G024082P01AtanSeries q11EdgeS000G024082P01AtanShifted
    q11EdgeS000G024082P01AtanIndex_exact q11EdgeS000G024082P01AtanRatio_exact q11EdgeS000G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01AtanSeries.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf1bb631a75ead68
  have hBridge5 : q11EdgeS000G024082P01AtanSeries.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dc83ac231099591
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P01AtanSeries.lo) = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P01AtanSeries.hi) = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P01AtanShifted.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18c3e800922a395
  have hBridge17 : q11EdgeS000G024082P01AtanShifted.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c8b5a1bc734b74
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P01AtanSeries.lo) = q11EdgeS000G024082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P01AtanSeries.hi) = q11EdgeS000G024082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c36990d8d33ceee0 : q11EdgeS000G024082P01AtanPositive.lo = N3.frac (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da0a0646bc7d2492 : q11EdgeS000G024082P01AtanPositive.hi = N3.frac (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P01AtanPositive_exact : atanP q11EdgeS000G024082P01AtanMagnitude = q11EdgeS000G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P01AtanMagnitude q11EdgeS000G024082P01AtanReduced q11EdgeS000G024082P01AtanShifted q11EdgeS000G024082P01AtanPositive
    q11EdgeS000G024082P01AtanReduced_exact q11EdgeS000G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01AtanMagnitude = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt7 : (1 : Int) * 107592655825000000000 < (5078036255256814868423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4970443599431814868422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P01AtanShifted.lo = N3.frac (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18c3e800922a395
  have hBridge24 : q11EdgeS000G024082P01AtanShifted.hi = N3.frac (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c8b5a1bc734b74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (251954917400667860715987714029587130481809931342521441624976635912004689834304243353907188801896823031161053366841965656173979936964021653112764418674375349123 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P01AtanShifted.hi) = N3.frac (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (251954917389851001988825467080350629399500673841268731917180550383852751797816629428008286575603687440839389827597470613783495345651173775214410020466734312573 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P01AtanShifted.lo) = N3.frac (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P01AtanPositive.lo = N3.frac (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36990d8d33ceee0
  have hBridge46 : q11EdgeS000G024082P01AtanPositive.hi = N3.frac (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da0a0646bc7d2492
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P01AtanShifted.hi) = q11EdgeS000G024082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P01AtanShifted.lo) = q11EdgeS000G024082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P01AtanValue_exact : atanI q11EdgeS000G024082P01AtanArgument = q11EdgeS000G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P01AtanArgument q11EdgeS000G024082P01AtanMagnitude q11EdgeS000G024082P01AtanPositive q11EdgeS000G024082P01AtanValue
    q11EdgeS000G024082P01AtanMagnitude_exact q11EdgeS000G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01AtanArgument = N3.frac (5078036255256814868423) (107592655825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt7 : (0 : Int) * 107592655825000000000 ≤ (5078036255256814868423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078036255256814868423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P01AtanPositive.lo = N3.frac (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36990d8d33ceee0
  have hBridge10 : q11EdgeS000G024082P01AtanPositive.hi = N3.frac (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da0a0646bc7d2492
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1703816027061 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200317461205020100903670445823326622037794621940933162729404295002175123887865003071795777048989221461540637999343899651254070151555922200073655340671445932316365288441380864 rfl
  have hInt13 : (351523156380892912203165956991549635413931098814101673247282609415603932722264542267515362149354365562027920504652613874160683498556442459173241410797874094395842085516338889 : Int) * 1099511627776 < ((1703816027061 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26528507922182530688243600166825999210818671849851227181787796806886948202978943581614840349195936629015809210696013269684685727073935538522011621272310867683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P01AtanPositive.lo) = N3.frac (1703816027061) 1099511627776 := root129_rdn_cert (1703816027061 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1703816027063 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200317462458773978299982704325925514992406726120068577586852425459603221724289779797272616198384714905519449062654958574336521929382293041160516403349905540452188709084725247 rfl
  have hInt17 : (351523156381099227411345975543950565966191306432305700012197933985604453831757171388172208578272733541875510692230325840196169984776641105921687372163672786404364548744026423 : Int) * 1099511627776 ≤ (1703816027063 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26528506668428653291931341664227106256206567670715812324339666349458850366554166856138001199800443185036998147384954346602233949247564697435150558593851259547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G024082P01AtanPositive.hi) = N3.frac (1703816027063) 1099511627776 := root129_rup_cert (1703816027063 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P01AtanValue.lo = N3.frac (1703816027061) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082P01AtanValue.hi = N3.frac (1703816027063) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703816027061 : Int) * 1099511627776 = (1703816027061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P01AtanPositive.lo) = q11EdgeS000G024082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703816027063 : Int) * 1099511627776 = (1703816027063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P01AtanPositive.hi) = q11EdgeS000G024082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P01 : EV := ⟨⟨((-577477019007 : Rat) / 1099511627776), ((-577477019003 : Rat) / 1099511627776)⟩, ⟨((194752418381 : Rat) / 274877906944), ((779009673525 : Rat) / 1099511627776)⟩, ⟨((1703816027061 : Rat) / 1099511627776), ((1703816027063 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082P01AtU_exact : edge q11EdgeS000G024082P01U q11EdgeS000G024082Y = q11EdgeS000G024082P01 := by
  refine q11Edge082_exact q11EdgeS000G024082P01U q11EdgeS000G024082Y q11EdgeS000G024082P01LogArgument q11EdgeS000G024082P01AtanArgument q11EdgeS000G024082P01LogValue q11EdgeS000G024082P01AtanValue q11EdgeS000G024082P01
    q11EdgeS000G024082P01LogArgument_exact q11EdgeS000G024082P01AtanArgument_exact q11EdgeS000G024082P01LogValue_exact q11EdgeS000G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P01U = N3.frac (5078036255256814868423) (2500882986944373822500) := rfl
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
  have hInt17 : 0 < (2500882986944373822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500882986944373822499 rfl
  have hInt18 : (0 : Int) * 2500882986944373822500 ≤ (5078036255256814868423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078036255256814868423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P01LogValue.lo = N3.frac (194752418381) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G024082P01LogValue.hi = N3.frac (779009673525) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194752418381 : Int) * (274877906944 : Int) = (194752418381 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) = N3.frac (194752418381) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779009673525 : Int) * (1099511627776 : Int) = (779009673525 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) = N3.frac (779009673525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P01AtanValue.lo = N3.frac (1703816027061) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082P01AtanValue.hi = N3.frac (1703816027063) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194752418381 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80125488563 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80125488563) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687437480963128354485504573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078036255256814868423 : Int) * (-80125488563 : Int) * (687437480963128354485504573440000 : Int) = (-406880135893079268367635436346149 : Int) * 2500882986944373822500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (-406880135893079268367635436346149) (687437480963128354485504573440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1703816027061 : Int) * (8592968512039104431068807168 : Int) = (572869035589665810251015625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.lo) = N3.frac (572869035589665810251015625) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687437480963128354485504573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687437480963128354485504573440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406880135893079268367635436346149 : Int) * 8592968512039104431068807168 + (572869035589665810251015625 : Int) * 687437480963128354485504573440000) * (687437480963128354485504573440000 : Int) = (-361050613045906003547554186346149 : Int) * 687437480963128354485504573440000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.lo)) = N3.frac (-361050613045906003547554186346149) (687437480963128354485504573440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779009673525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320501954251 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320501954251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078036255256814868423 : Int) * (-320501954251 : Int) * (2749749923852513417942018293760000 : Int) = (-1627520543567239037215284930516173 : Int) * 2500882986944373822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1627520543567239037215284930516173) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1703816027063 : Int) * (8592968512039104431068807168 : Int) = (572869035590338264349921875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.hi) = N3.frac (572869035590338264349921875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1627520543567239037215284930516173 : Int) * 8592968512039104431068807168 + (572869035590338264349921875 : Int) * 2749749923852513417942018293760000) * (2749749923852513417942018293760000 : Int) = (-1444202452178330792623309930516173 : Int) * 2749749923852513417942018293760000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.hi)) = N3.frac (-1444202452178330792623309930516173) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687437480963128354485504573440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-577477019007 : Int) * 687437480963128354485504573440000 ≤ (-361050613045906003547554186346149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641862056144224209378786595045376 rfl
  have hInt80 : (-361050613045906003547554186346149 : Int) * 1099511627776 < ((-577477019007 : Int)+1) * 687437480963128354485504573440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45575424818904145106717978394623 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.lo))) = N3.frac (-577477019007) 1099511627776 := root129_rdn_cert (-577477019007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749749923852513417942018293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-577477019003 : Int)-1) * 2749749923852513417942018293760000 < (-1444202452178330792623309930516173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138157114228097892976343491018751 rfl
  have hInt84 : (-1444202452178330792623309930516173 : Int) * 1099511627776 ≤ (-577477019003 : Int) * 2749749923852513417942018293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2611592809624415524965674802741248 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.hi))) = N3.frac (-577477019003) 1099511627776 := root129_rup_cert (-577477019003 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P01.g.lo = N3.frac (-577477019007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-577477019007 : Int) * 1099511627776 = (-577477019007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.lo))) = q11EdgeS000G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P01.g.hi = N3.frac (-577477019003) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-577477019003 : Int) * 1099511627776 = (-577477019003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P01AtanValue.hi))) = q11EdgeS000G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P01.l.lo = N3.frac (194752418381) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194752418381 : Int) * 274877906944 = (194752418381 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.lo) = q11EdgeS000G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P01.l.hi = N3.frac (779009673525) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779009673525 : Int) * 1099511627776 = (779009673525 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P01LogValue.hi) = q11EdgeS000G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P01.a.lo = N3.frac (1703816027061) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703816027061 : Int) * 1099511627776 = (1703816027061 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082P01AtanValue.lo = q11EdgeS000G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P01.a.hi = N3.frac (1703816027063) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703816027063 : Int) * 1099511627776 = (1703816027063 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082P01AtanValue.hi = q11EdgeS000G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P01_exact : edge (q11EdgeS000G024082X - pinnedEdge 1) q11EdgeS000G024082Y = q11EdgeS000G024082P01 := by
  rw [q11EdgeS000G024082P01U_exact]
  exact q11EdgeS000G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
