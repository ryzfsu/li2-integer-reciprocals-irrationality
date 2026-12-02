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
def q11EdgeS000G024082P05U : Rat := ((3827594761784627957173 : Rat) / 2500882986944373822500)
def q11EdgeS000G024082P05LogArgument : Rat := ((14662057840028599744465280372483475122151929 : Rat) / 6254415714387813047119909886623261506250000)
def q11EdgeS000G024082P05AtanArgument : Rat := ((3827594761784627957173 : Rat) / 107592655825000000000)
theorem q11EdgeS000G024082P05U_exact : q11EdgeS000G024082X - pinnedEdge 5 = q11EdgeS000G024082P05U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (28 : Int) * 5001765973888747645000) * (2500882986944373822500 : Int) = (3827594761784627957173 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 5) = N3.frac (3827594761784627957173) (2500882986944373822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P05U = N3.frac (3827594761784627957173) (2500882986944373822500) := rfl
  have hInt9 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827594761784627957173 : Int) * 2500882986944373822500 = (3827594761784627957173 : Int) * 2500882986944373822500 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 5) = q11EdgeS000G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P05LogArgument_exact : q11EdgeS000G024082P05U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P05LogArgument := by
  have hBridge1 : q11EdgeS000G024082P05U = N3.frac (3827594761784627957173) (2500882986944373822500) := rfl
  have hInt2 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827594761784627957173 : Int) * (3827594761784627957173 : Int) * (6254415714387813047119909886623261506250000 : Int) = (14650481660441122838034655372483475122151929 : Int) * 2500882986944373822500 * 2500882986944373822500 := rfl
  have hBridge6 : (q11EdgeS000G024082P05U * q11EdgeS000G024082P05U) = N3.frac (14650481660441122838034655372483475122151929) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05U ^ 2) = (q11EdgeS000G024082P05U * q11EdgeS000G024082P05U) := pow_two q11EdgeS000G024082P05U
  have hBridge8 : (q11EdgeS000G024082P05U ^ 2) = N3.frac (14650481660441122838034655372483475122151929) (6254415714387813047119909886623261506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14650481660441122838034655372483475122151929 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 6254415714387813047119909886623261506250000) * (6254415714387813047119909886623261506250000 : Int) = (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P05U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P05LogArgument = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := rfl
  have hInt23 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 = (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P05U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P05AtanArgument_exact : q11EdgeS000G024082P05U / q11EdgeS000G024082Y = q11EdgeS000G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P05U = N3.frac (3827594761784627957173) (2500882986944373822500) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827594761784627957173 : Int) * 1000353194777749529 * (107592655825000000000 : Int) = (3827594761784627957173 : Int) * 2500882986944373822500 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P05U / q11EdgeS000G024082Y) = N3.frac (3827594761784627957173) (107592655825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P05AtanArgument = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hInt10 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827594761784627957173 : Int) * 107592655825000000000 = (3827594761784627957173 : Int) * 107592655825000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P05U / q11EdgeS000G024082Y) = q11EdgeS000G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P05LogK : Int := 1
def q11EdgeS000G024082P05LogDown : Rat := ((161097213337 : Rat) / 137438953472)
def q11EdgeS000G024082P05LogUp : Rat := ((1288777706697 : Rat) / 1099511627776)
def q11EdgeS000G024082P05LogY : Rat := ((23658259865 : Rat) / 298536166809)
theorem q11EdgeS000G024082P05LogK_exact : logRed q11EdgeS000G024082P05LogArgument = q11EdgeS000G024082P05LogK := by
  have hBridge1 : q11EdgeS000G024082P05LogArgument = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := rfl
  have hInt2 : (6254415714387813047119909886623261506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1236427853399860125181665301450055480993831 : Int) * 14662057840028599744465280372483475122151929 + (2898524423291487294193002711409178474402207 : Int) * 6254415714387813047119909886623261506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P05LogArgument.num = (14662057840028599744465280372483475122151929 : Int) ∧ q11EdgeS000G024082P05LogArgument.den = (6254415714387813047119909886623261506250000 : Nat) := N3.canonical hInt2 (-1236427853399860125181665301450055480993831) (2898524423291487294193002711409178474402207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14662057840028599744465280372483475122151929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14662057840028599744465280372483475122151929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14662057840028599744465280372483475122151929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6254415714387813047119909886623261506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6254415714387813047119909886623261506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6254415714387813047119909886623261506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12508831428775626094239819773246523012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14662057840028599744465280372483475122151929 : Int) * 1 * (12508831428775626094239819773246523012500000 : Int) = (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P05LogArgument / pow2z (1 : Int)) = N3.frac (14662057840028599744465280372483475122151929) (12508831428775626094239819773246523012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12508831428775626094239819773246523012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12508831428775626094239819773246523012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14662057840028599744465280372483475122151929 : Int) * 3 ≤ (4 : Int) * 12508831428775626094239819773246523012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6049152195016705143563437975535666683544213 rfl
  have hBridge42 : (q11EdgeS000G024082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12508831428775626094239819773246523012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12508831428775626094239819773246523012499999 rfl
  have hInt45 : (2 : Int) * 12508831428775626094239819773246523012500000 ≤ (14662057840028599744465280372483475122151929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18968510662534547044916201570957379341455787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14662057840028599744465280372483475122151929 : Int) - (Nat.log2 6254415714387813047119909886623261506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G024082P05LogDown_exact : rdn (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK) = q11EdgeS000G024082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogArgument = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := rfl
  have hInt10 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508831428775626094239819773246523012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14662057840028599744465280372483475122151929 : Int) * 1 * (12508831428775626094239819773246523012500000 : Int) = (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK) = N3.frac (14662057840028599744465280372483475122151929) (12508831428775626094239819773246523012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508831428775626094239819773246523012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288777706696 : Int) * 12508831428775626094239819773246523012500000 ≤ (14662057840028599744465280372483475122151929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11407854555027566256520668512928549068379904 rfl
  have hInt18 : (14662057840028599744465280372483475122151929 : Int) * 1099511627776 < ((1288777706696 : Int)+1) * 12508831428775626094239819773246523012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100976873748059837719151260317973944120095 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK)) = N3.frac (1288777706696) 1099511627776 := root129_rdn_cert (1288777706696 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P05LogDown = N3.frac (161097213337) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288777706696 : Int) * 137438953472 = (161097213337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK)) = q11EdgeS000G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P05LogUp_exact : rup (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK) = q11EdgeS000G024082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogArgument = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := rfl
  have hInt10 : (6254415714387813047119909886623261506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508831428775626094239819773246523012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14662057840028599744465280372483475122151929 : Int) * 1 * (12508831428775626094239819773246523012500000 : Int) = (14662057840028599744465280372483475122151929 : Int) * 6254415714387813047119909886623261506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK) = N3.frac (14662057840028599744465280372483475122151929) (12508831428775626094239819773246523012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508831428775626094239819773246523012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288777706697 : Int)-1) * 12508831428775626094239819773246523012500000 < (14662057840028599744465280372483475122151929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11407854555027566256520668512928549068379903 rfl
  have hInt18 : (14662057840028599744465280372483475122151929 : Int) * 1099511627776 ≤ (1288777706697 : Int) * 12508831428775626094239819773246523012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100976873748059837719151260317973944120096 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK)) = N3.frac (1288777706697) 1099511627776 := root129_rup_cert (1288777706697 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P05LogUp = N3.frac (1288777706697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288777706697 : Int) * 1099511627776 = (1288777706697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P05LogArgument / pow2z q11EdgeS000G024082P05LogK)) = q11EdgeS000G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P05LogY_exact : logCoordinate q11EdgeS000G024082P05LogDown = q11EdgeS000G024082P05LogY := by
  have hBridge1 : q11EdgeS000G024082P05LogDown = N3.frac (161097213337) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((161097213337 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23658259865 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P05LogDown - (1 : Rat)) = N3.frac (23658259865) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((161097213337 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298536166809 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P05LogDown + (1 : Rat)) = N3.frac (298536166809) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23658259865 : Int) * 137438953472 * (298536166809 : Int) = (23658259865 : Int) * 137438953472 * (298536166809 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P05LogDown - (1 : Rat)) / (q11EdgeS000G024082P05LogDown + (1 : Rat))) = N3.frac (23658259865) (298536166809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P05LogDown = ((q11EdgeS000G024082P05LogDown - (1 : Rat)) / (q11EdgeS000G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P05LogDown = N3.frac (23658259865) (298536166809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt23 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23658259865 : Int) * 298536166809 = (23658259865 : Int) * 298536166809 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P05LogDown = q11EdgeS000G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P05LogH0 : Rat := ((433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652 : Rat) / 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877)
def q11EdgeS000G024082P05LogH1 : Rat := ((1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879 : Rat) / 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717)
def q11EdgeS000G024082P05LogH2 : Rat := ((54755251598529818506196547048432100716613413044135160047666882136859232 : Rat) / 272547650591216830578667873266593931286449129748956837943716081292696785)
def q11EdgeS000G024082P05LogH3 : Rat := ((87802629638165672789093741827638037342713693271 : Rat) / 611615571645395269975744691022265908312773722797)
def q11EdgeS000G024082P05LogH4 : Rat := ((109488854573520070447924 : Rat) / 980362271823121805667291)
def q11EdgeS000G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P05LogP1 : Rat := ((559713259839869818225 : Rat) / 89123842893011073242481)
def q11EdgeS000G024082P05LogP2 : Rat := ((313278933240573627894286002115294542150625 : Rat) / 7943059372018120389295385597691765043023035361)
def q11EdgeS000G024082P05LogP3 : Rat := ((175346372963238417012646608776335176044773580245255019320140625 : Rat) / 707915975561602157347189281211932289055712025321965812840820990370641)
def q11EdgeS000G024082P05LogP4 : Rat := ((98143690012351787967197581517248818299502264502567067451648657552222244800187890625 : Rat) / 63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321)
def q11EdgeS000G024082P05LogP5 : Rat := ((54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625 : Rat) / 5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401)
def q11EdgeS000G024082P05LogP6 : Rat := ((30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625 : Rat) / 501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881)
theorem q11EdgeS000G024082P05LogH6_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 6 0 = q11EdgeS000G024082P05LogH6 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P05LogH5_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 5 1 = q11EdgeS000G024082P05LogH5 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89123842893011073242481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH6)) = q11EdgeS000G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 5 0 q11EdgeS000G024082P05LogH6 q11EdgeS000G024082P05LogH5 q11EdgeS000G024082P05LogH6_exact hBridge32
theorem q11EdgeS000G024082P05LogH4_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 4 2 = q11EdgeS000G024082P05LogH4 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH4 = N3.frac (109488854573520070447924) (980362271823121805667291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (1 : Int) * (980362271823121805667291 : Int) = (559713259839869818225 : Int) * 89123842893011073242481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH5) = N3.frac (559713259839869818225) (980362271823121805667291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 980362271823121805667291 + (559713259839869818225 : Int) * 9) * (980362271823121805667291 : Int) = (109488854573520070447924 : Int) * 9 * 980362271823121805667291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH5)) = N3.frac (109488854573520070447924) (980362271823121805667291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109488854573520070447924 : Int) * 980362271823121805667291 = (109488854573520070447924 : Int) * 980362271823121805667291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH5)) = q11EdgeS000G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 4 1 q11EdgeS000G024082P05LogH5 q11EdgeS000G024082P05LogH4 q11EdgeS000G024082P05LogH5_exact hBridge32
theorem q11EdgeS000G024082P05LogH3_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 3 3 = q11EdgeS000G024082P05LogH3 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH3 = N3.frac (87802629638165672789093741827638037342713693271) (611615571645395269975744691022265908312773722797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH4 = N3.frac (109488854573520070447924) (980362271823121805667291) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (980362271823121805667291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87373653092199324282249241574609415473253388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (109488854573520070447924 : Int) * (87373653092199324282249241574609415473253388971 : Int) = (61282363709478358120642893289803124208614900 : Int) * 89123842893011073242481 * 980362271823121805667291 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH4) = N3.frac (61282363709478358120642893289803124208614900) (87373653092199324282249241574609415473253388971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87373653092199324282249241574609415473253388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (611615571645395269975744691022265908312773722797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87373653092199324282249241574609415473253388971 + (61282363709478358120642893289803124208614900 : Int) * 7) * (611615571645395269975744691022265908312773722797 : Int) = (87802629638165672789093741827638037342713693271 : Int) * 7 * 87373653092199324282249241574609415473253388971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH4)) = N3.frac (87802629638165672789093741827638037342713693271) (611615571645395269975744691022265908312773722797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611615571645395269975744691022265908312773722797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611615571645395269975744691022265908312773722797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87802629638165672789093741827638037342713693271 : Int) * 611615571645395269975744691022265908312773722797 = (87802629638165672789093741827638037342713693271 : Int) * 611615571645395269975744691022265908312773722797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH4)) = q11EdgeS000G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 3 2 q11EdgeS000G024082P05LogH4 q11EdgeS000G024082P05LogH3 q11EdgeS000G024082P05LogH4_exact hBridge32
theorem q11EdgeS000G024082P05LogH2_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 2 4 = q11EdgeS000G024082P05LogH2 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH2 = N3.frac (54755251598529818506196547048432100716613413044135160047666882136859232) (272547650591216830578667873266593931286449129748956837943716081292696785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH3 = N3.frac (87802629638165672789093741827638037342713693271) (611615571645395269975744691022265908312773722797) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (611615571645395269975744691022265908312773722797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54509530118243366115733574653318786257289825949791367588743216258539357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (87802629638165672789093741827638037342713693271 : Int) * (54509530118243366115733574653318786257289825949791367588743216258539357 : Int) = (49144296057290478092594479022662891864717418868758491784733175663975 : Int) * 89123842893011073242481 * 611615571645395269975744691022265908312773722797 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH3) = N3.frac (49144296057290478092594479022662891864717418868758491784733175663975) (54509530118243366115733574653318786257289825949791367588743216258539357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54509530118243366115733574653318786257289825949791367588743216258539357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272547650591216830578667873266593931286449129748956837943716081292696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54509530118243366115733574653318786257289825949791367588743216258539357 + (49144296057290478092594479022662891864717418868758491784733175663975 : Int) * 5) * (272547650591216830578667873266593931286449129748956837943716081292696785 : Int) = (54755251598529818506196547048432100716613413044135160047666882136859232 : Int) * 5 * 54509530118243366115733574653318786257289825949791367588743216258539357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH3)) = N3.frac (54755251598529818506196547048432100716613413044135160047666882136859232) (272547650591216830578667873266593931286449129748956837943716081292696785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272547650591216830578667873266593931286449129748956837943716081292696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272547650591216830578667873266593931286449129748956837943716081292696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54755251598529818506196547048432100716613413044135160047666882136859232 : Int) * 272547650591216830578667873266593931286449129748956837943716081292696785 = (54755251598529818506196547048432100716613413044135160047666882136859232 : Int) * 272547650591216830578667873266593931286449129748956837943716081292696785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH3)) = q11EdgeS000G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 2 3 q11EdgeS000G024082P05LogH3 q11EdgeS000G024082P05LogH2 q11EdgeS000G024082P05LogH3_exact hBridge32
theorem q11EdgeS000G024082P05LogH1_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 1 5 = q11EdgeS000G024082P05LogH1 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH1 = N3.frac (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879) (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH2 = N3.frac (54755251598529818506196547048432100716613413044135160047666882136859232) (272547650591216830578667873266593931286449129748956837943716081292696785) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272547650591216830578667873266593931286449129748956837943716081292696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (54755251598529818506196547048432100716613413044135160047666882136859232 : Int) * (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) = (6129448073113073506340632077813259387600251511632600143548173343751126280518710150450620640 : Int) * 89123842893011073242481 * 272547650591216830578667873266593931286449129748956837943716081292696785 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH2) = N3.frac (6129448073113073506340632077813259387600251511632600143548173343751126280518710150450620640) (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 + (6129448073113073506340632077813259387600251511632600143548173343751126280518710150450620640 : Int) * 3) * (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) = (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879 : Int) * 3 * 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH2)) = N3.frac (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879) (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879 : Int) * 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 = (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879 : Int) * 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH2)) = q11EdgeS000G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 1 4 q11EdgeS000G024082P05LogH2 q11EdgeS000G024082P05LogH1 q11EdgeS000G024082P05LogH2_exact hBridge32
theorem q11EdgeS000G024082P05LogH0_exact : hsum (q11EdgeS000G024082P05LogY ^ 2) 0 6 = q11EdgeS000G024082P05LogH0 := by
  have hBridge1 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt2 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge6 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge8 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P05LogH0 = N3.frac (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652) (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P05LogH1 = N3.frac (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879) (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717) := rfl
  have hInt19 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559713259839869818225 : Int) * (1625495714216505430867221780158626467528091930961012577411347829040503019895490186446098228879 : Int) * (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) = (909811505059857676326424863365545217716392531678283786780210159927242230493542299140452168907748884910100175519775 : Int) * 89123842893011073242481 * 4858098798430177072082643444242439624421475038348139931803398967090255680844914428886942824717 := rfl
  have hBridge23 : ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH1) = N3.frac (909811505059857676326424863365545217716392531678283786780210159927242230493542299140452168907748884910100175519775) (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 + (909811505059857676326424863365545217716392531678283786780210159927242230493542299140452168907748884910100175519775 : Int) * 1) * (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) = (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652 : Int) * 1 * 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH1)) = N3.frac (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652) (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652 : Int) * 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 = (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652 : Int) * 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P05LogY ^ 2) * q11EdgeS000G024082P05LogH1)) = q11EdgeS000G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 0 5 q11EdgeS000G024082P05LogH1 q11EdgeS000G024082P05LogH0 q11EdgeS000G024082P05LogH1_exact hBridge32
theorem q11EdgeS000G024082P05LogP0_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P05LogP0 := by
  have hBridge1 : q11EdgeS000G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P05LogP1_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P05LogP1 := by
  have hBridge1 : q11EdgeS000G024082P05LogP1 = N3.frac (559713259839869818225) (89123842893011073242481) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (559713259839869818225 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 1 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP0 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559713259839869818225 : Int) * 89123842893011073242481 = (559713259839869818225 : Int) * 89123842893011073242481 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP0 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 0 q11EdgeS000G024082P05LogP0 q11EdgeS000G024082P05LogP1 q11EdgeS000G024082P05LogP0_exact hBridge19
theorem q11EdgeS000G024082P05LogP2_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P05LogP2 := by
  have hBridge1 : q11EdgeS000G024082P05LogP2 = N3.frac (313278933240573627894286002115294542150625) (7943059372018120389295385597691765043023035361) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP1 = N3.frac (559713259839869818225) (89123842893011073242481) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7943059372018120389295385597691765043023035361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559713259839869818225 : Int) * (559713259839869818225 : Int) * (7943059372018120389295385597691765043023035361 : Int) = (313278933240573627894286002115294542150625 : Int) * 89123842893011073242481 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP1 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (313278933240573627894286002115294542150625) (7943059372018120389295385597691765043023035361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7943059372018120389295385597691765043023035361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7943059372018120389295385597691765043023035361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313278933240573627894286002115294542150625 : Int) * 7943059372018120389295385597691765043023035361 = (313278933240573627894286002115294542150625 : Int) * 7943059372018120389295385597691765043023035361 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP1 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 1 q11EdgeS000G024082P05LogP1 q11EdgeS000G024082P05LogP2 q11EdgeS000G024082P05LogP1_exact hBridge19
theorem q11EdgeS000G024082P05LogP3_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P05LogP3 := by
  have hBridge1 : q11EdgeS000G024082P05LogP3 = N3.frac (175346372963238417012646608776335176044773580245255019320140625) (707915975561602157347189281211932289055712025321965812840820990370641) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP2 = N3.frac (313278933240573627894286002115294542150625) (7943059372018120389295385597691765043023035361) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (7943059372018120389295385597691765043023035361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707915975561602157347189281211932289055712025321965812840820990370641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313278933240573627894286002115294542150625 : Int) * (559713259839869818225 : Int) * (707915975561602157347189281211932289055712025321965812840820990370641 : Int) = (175346372963238417012646608776335176044773580245255019320140625 : Int) * 7943059372018120389295385597691765043023035361 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP2 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (175346372963238417012646608776335176044773580245255019320140625) (707915975561602157347189281211932289055712025321965812840820990370641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707915975561602157347189281211932289055712025321965812840820990370641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707915975561602157347189281211932289055712025321965812840820990370641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175346372963238417012646608776335176044773580245255019320140625 : Int) * 707915975561602157347189281211932289055712025321965812840820990370641 = (175346372963238417012646608776335176044773580245255019320140625 : Int) * 707915975561602157347189281211932289055712025321965812840820990370641 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP2 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 2 q11EdgeS000G024082P05LogP2 q11EdgeS000G024082P05LogP3 q11EdgeS000G024082P05LogP2_exact hBridge19
theorem q11EdgeS000G024082P05LogP4_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P05LogP4 := by
  have hBridge1 : q11EdgeS000G024082P05LogP4 = N3.frac (98143690012351787967197581517248818299502264502567067451648657552222244800187890625) (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP3 = N3.frac (175346372963238417012646608776335176044773580245255019320140625) (707915975561602157347189281211932289055712025321965812840820990370641) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (707915975561602157347189281211932289055712025321965812840820990370641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175346372963238417012646608776335176044773580245255019320140625 : Int) * (559713259839869818225 : Int) * (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 : Int) = (98143690012351787967197581517248818299502264502567067451648657552222244800187890625 : Int) * 707915975561602157347189281211932289055712025321965812840820990370641 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP3 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (98143690012351787967197581517248818299502264502567067451648657552222244800187890625) (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98143690012351787967197581517248818299502264502567067451648657552222244800187890625 : Int) * 63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 = (98143690012351787967197581517248818299502264502567067451648657552222244800187890625 : Int) * 63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP3 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 3 q11EdgeS000G024082P05LogP3 q11EdgeS000G024082P05LogP4 q11EdgeS000G024082P05LogP3_exact hBridge19
theorem q11EdgeS000G024082P05LogP5_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P05LogP5 := by
  have hBridge1 : q11EdgeS000G024082P05LogP5 = N3.frac (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625) (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP4 = N3.frac (98143690012351787967197581517248818299502264502567067451648657552222244800187890625) (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98143690012351787967197581517248818299502264502567067451648657552222244800187890625 : Int) * (559713259839869818225 : Int) * (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 : Int) = (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625 : Int) * 63092192187404897040034330444707008109369805692832986127316869702470852997985901673856400321 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP4 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625) (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625 : Int) * 5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 = (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625 : Int) * 5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP4 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 4 q11EdgeS000G024082P05LogP4 q11EdgeS000G024082P05LogP5 q11EdgeS000G024082P05LogP4_exact hBridge19
theorem q11EdgeS000G024082P05LogP6_exact : (q11EdgeS000G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P05LogP6 := by
  have hBridge1 : q11EdgeS000G024082P05LogP6 = N3.frac (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625) (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881) := rfl
  have hBridge2 : q11EdgeS000G024082P05LogP5 = N3.frac (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625) (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401) := rfl
  have hBridge3 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hInt4 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge8 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge10 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge9.trans hBridge8
  have hInt11 : (5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54932324669527092588201787612701475855864635269910847685181968028016747324359138259189552020064931640625 : Int) * (559713259839869818225 : Int) * (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 : Int) = (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625 : Int) * 5623018624285934692317609386099565353461130245069779156925573784850787045340330888289805151345172804352128239236401 * 89123842893011073242481 := rfl
  have hBridge15 : (q11EdgeS000G024082P05LogP5 * (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625) (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625 : Int) * 501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 = (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625 : Int) * 501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 := rfl
  have hBridge19 : (q11EdgeS000G024082P05LogP5 * (q11EdgeS000G024082P05LogY ^ 2)) = q11EdgeS000G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05LogY ^ 2) 5 q11EdgeS000G024082P05LogP5 q11EdgeS000G024082P05LogP6 q11EdgeS000G024082P05LogP5_exact hBridge19
def q11EdgeS000G024082P05LogPositive : QI := ⟨((936756780923 : Rat) / 1099511627776), ((936756780925 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P05LogPositive_exact : logPos q11EdgeS000G024082P05LogArgument q11EdgeS000G024082P05LogK = q11EdgeS000G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P05LogArgument q11EdgeS000G024082P05LogK q11EdgeS000G024082P05LogDown q11EdgeS000G024082P05LogUp q11EdgeS000G024082P05LogY q11EdgeS000G024082P05LogH0 q11EdgeS000G024082P05LogP6 q11EdgeS000G024082P05LogPositive
    q11EdgeS000G024082P05LogDown_exact q11EdgeS000G024082P05LogUp_exact q11EdgeS000G024082P05LogY_exact q11EdgeS000G024082P05LogH0_exact q11EdgeS000G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05LogDown = N3.frac (161097213337) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G024082P05LogUp = N3.frac (1288777706697) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P05LogY = N3.frac (23658259865) (298536166809) := rfl
  have hBridge7 : q11EdgeS000G024082P05LogH0 = N3.frac (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652) (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877) := rfl
  have hBridge8 : q11EdgeS000G024082P05LogP6 = N3.frac (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625) (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (161097213337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161097213336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298536166809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298536166808 rfl
  have hInt15 : (0 : Int) * 298536166809 ≤ (23658259865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23658259865 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23658259865 : Int) * (433882245575076828984782347593032077434223421402051278870049391593437844721699020697455448822486054820023974596722652 : Int) * (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) = (10264898916624913987462144909820710151219660147999131799563212071702698959151474035976414552502583340270762996539423078347961980 : Int) * 298536166809 * 432972434070016971308455922729666532216507028870372995083269181433510602491205478398314996653578305935113874421202877 := rfl
  have hBridge21 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0) = N3.frac (10264898916624913987462144909820710151219660147999131799563212071702698959151474035976414552502583340270762996539423078347961980) (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10264898916624913987462144909820710151219660147999131799563212071702698959151474035976414552502583340270762996539423078347961980 : Int) * (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) = (20529797833249827974924289819641420302439320295998263599126424143405397918302948071952829105005166680541525993078846156695923960 : Int) * 1 * 129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) = N3.frac (20529797833249827974924289819641420302439320295998263599126424143405397918302948071952829105005166680541525993078846156695923960) (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149609915810442912171091097852112961668920373420905655089576496346025919736496572550487720528443001294589482055973331983922624568642598321561655708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23658259865 : Int) * (30746350511363108516209569943096752987295454498022402721671752790304498465234770644047835424263748271097551236583769775390625 : Int) * (149609915810442912171091097852112961668920373420905655089576496346025919736496572550487720528443001294589482055973331983922624568642598321561655708729 : Int) = (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 298536166809 * 501145028455334902876474810174405603634054307781777166971852811514290684705301027493932474787164075764856391845685158898849565246554750881 := rfl
  have hBridge31 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) = N3.frac (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625) (149609915810442912171091097852112961668920373420905655089576496346025919736496572550487720528443001294589482055973331983922624568642598321561655708729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298536166809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23658259865 : Int) * (23658259865 : Int) * (89123842893011073242481 : Int) = (559713259839869818225 : Int) * 298536166809 * 298536166809 := rfl
  have hBridge36 : (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) = N3.frac (559713259839869818225) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082P05LogY ^ 2) = (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogY) := pow_two q11EdgeS000G024082P05LogY
  have hBridge38 : (q11EdgeS000G024082P05LogY ^ 2) = N3.frac (559713259839869818225) (89123842893011073242481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 89123842893011073242481 - (559713259839869818225 : Int) * 1) * (89123842893011073242481 : Int) = (88564129633171203424256 : Int) * 1 * 89123842893011073242481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2)) = N3.frac (88564129633171203424256) (89123842893011073242481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (149609915810442912171091097852112961668920373420905655089576496346025919736496572550487720528443001294589482055973331983922624568642598321561655708729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89123842893011073242481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148670339475262260848539317482896002111158357033806978098222515453179217483360763623936891546922976397323633084312264584255981225204186042825864904704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88564129633171203424256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 89123842893011073242481 * (148670339475262260848539317482896002111158357033806978098222515453179217483360763623936891546922976397323633084312264584255981225204186042825864904704 : Int) = (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 149609915810442912171091097852112961668920373420905655089576496346025919736496572550487720528443001294589482055973331983922624568642598321561655708729 * (88564129633171203424256 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))) = N3.frac (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625) (148670339475262260848539317482896002111158357033806978098222515453179217483360763623936891546922976397323633084312264584255981225204186042825864904704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (148670339475262260848539317482896002111158357033806978098222515453179217483360763623936891546922976397323633084312264584255981225204186042825864904704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * (74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 : Int) = (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 1 * 148670339475262260848539317482896002111158357033806978098222515453179217483360763623936891546922976397323633084312264584255981225204186042825864904704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2)))) = N3.frac (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625) (74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G024082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G024082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G024082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288777706697 : Int) * 137438953472 - (161097213337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288777706696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (161097213337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1288777706696 : Int) = (1 : Int) * 1099511627776 * (161097213337 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) / q11EdgeS000G024082P05LogDown) = N3.frac (1) (1288777706696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20529797833249827974924289819641420302439320295998263599126424143405397918302948071952829105005166680541525993078846156695923960 : Int) * 74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 - (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493) * (1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368 : Int) = (303033946107770505623555755560748452158847749078549227013456420175990222166423973413770243068460487108603023572564777679061441888777599215889506944585 : Int) * 129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 * 74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) = N3.frac (303033946107770505623555755560748452158847749078549227013456420175990222166423973413770243068460487108603023572564777679061441888777599215889506944585) (1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((303033946107770505623555755560748452158847749078549227013456420175990222166423973413770243068460487108603023572564777679061441888777599215889506944585 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368) * (909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000 : Int) = (775105677281980285399627292005167293797155889536337632526039417948767607888149150066287379908001214822973128129791494951086655688974966790450229109192190291985228253 : Int) * 1907936023265865680889587907697165360426532248600522885593855614982466624369796466507190108185511530432319957915340728831285092390120387549598599610368 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogK : Rat) * L2.lo)) = N3.frac (775105677281980285399627292005167293797155889536337632526039417948767607888149150066287379908001214822973128129791494951086655688974966790450229109192190291985228253) (909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20529797833249827974924289819641420302439320295998263599126424143405397918302948071952829105005166680541525993078846156695923960 : Int) * 74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 + (727405150298204056650680570513676245011150906047497132180993594743062677169017872130557105957984282896570335920250920187524088134765625 : Int) * 129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493) * (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) = (909101838323423537263813190106969561284402353377379398279900575086326539512862351893594757957689567120126600297260404868916044308041676357241274740005 : Int) * 129257930801225341332002164340247742474731714874166651298227785193483406967784609654614011985498929927388790344618500414502709493 * 74335169737631130424269658741448001055579178516903489049111257726589608741680381811968445773461488198661816542156132292127990612602093021412932452352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) = N3.frac (909101838323423537263813190106969561284402353377379398279900575086326539512862351893594757957689567120126600297260404868916044308041676357241274740005) (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288777706696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((909101838323423537263813190106969561284402353377379398279900575086326539512862351893594757957689567120126600297260404868916044308041676357241274740005 : Int) * 1288777706696 + (1 : Int) * 5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104) * (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) = (909101838327864805948132341448948652276743005141113820853968915266964333754178546015557105349999111415975159739509448942573140539056489008247864667429 : Int) * 5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 * 1288777706696 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) / q11EdgeS000G024082P05LogDown)) = N3.frac (909101838327864805948132341448948652276743005141113820853968915266964333754178546015557105349999111415975159739509448942573140539056489008247864667429) (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((909101838327864805948132341448948652276743005141113820853968915266964333754178546015557105349999111415975159739509448942573140539056489008247864667429 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104) * (2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000 : Int) = (2325317031848112033625786975329476687625287878888743520773232032668627212126365419244116740257358899352536623076113286092600641823198987107587831373808966602468973161 : Int) * 5723808069797597042668763723091496081279596745801568656781566844947399873109389399521570324556534591296959873746022186493855277170361162648795798831104 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) / q11EdgeS000G024082P05LogDown)) + ((q11EdgeS000G024082P05LogK : Rat) * L2.hi)) = N3.frac (2325317031848112033625786975329476687625287878888743520773232032668627212126365419244116740257358899352536623076113286092600641823198987107587831373808966602468973161) (2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936756780923 : Int) * 909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000 ≤ (775105677281980285399627292005167293797155889536337632526039417948767607888149150066287379908001214822973128129791494951086655688974966790450229109192190291985228253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446982166073999713147818883934865934526977412883396891300244718960329902110202889943019288752909571514919520269487545514555630212774307538073160367423043002934755328 rfl
  have hInt114 : (775105677281980285399627292005167293797155889536337632526039417948767607888149150066287379908001214822973128129791494951086655688974966790450229109192190291985228253 : Int) * 1099511627776 < ((936756780923 : Int)+1) * 909774791367466774411004976128180198872820019054662173077514464846833526787660821202845625012164845672759989698095669189112230486927217268752384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462792625293467061263186092193314264345842606171265281777269745886503624677457931259826336259255274157840469428608123674556600274152909730679223632576956997065244671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogK : Rat) * L2.lo))) = N3.frac (936756780923) 1099511627776 := root129_rdn_cert (936756780923 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936756780925 : Int)-1) * 2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000 < (2325317031848112033625786975329476687625287878888743520773232032668627212126365419244116740257358899352536623076113286092600641823198987107587831373808966602468973161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998856950966531820793821830221908674555697989540657157128515408007668257899492647002595071191597720916978487320567099253443375345454686234330754345080980786366119935 rfl
  have hInt118 : (2325317031848112033625786975329476687625287878888743520773232032668627212126365419244116740257358899352536623076113286092600641823198987107587831373808966602468973161 : Int) * 1099511627776 ≤ (936756780925 : Int) * 2729324374102400323233014928384540596618460057163986519232543394540500580362982463608536875036494537018279969094287007567336691460781651806257152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730467423135868502439193098162631922062762067623329362104027986532832322463489816605941803844896816101301481773719908313893316115326965571926397654919019213633880064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) / q11EdgeS000G024082P05LogDown)) + ((q11EdgeS000G024082P05LogK : Rat) * L2.hi))) = N3.frac (936756780925) 1099511627776 := root129_rup_cert (936756780925 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082P05LogPositive.lo = N3.frac (936756780923) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G024082P05LogPositive.hi = N3.frac (936756780925) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936756780923 : Int) * 1099511627776 = (936756780923 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogK : Rat) * L2.lo))) = q11EdgeS000G024082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936756780925 : Int) * 1099511627776 = (936756780925 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082P05LogY * q11EdgeS000G024082P05LogP6) / ((1 : Rat) - (q11EdgeS000G024082P05LogY ^ 2))))) + ((q11EdgeS000G024082P05LogUp - q11EdgeS000G024082P05LogDown) / q11EdgeS000G024082P05LogDown)) + ((q11EdgeS000G024082P05LogK : Rat) * L2.hi))) = q11EdgeS000G024082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082P05LogValue : QI := ⟨((936756780923 : Rat) / 1099511627776), ((936756780925 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082P05LogValue_exact : logI q11EdgeS000G024082P05LogArgument = q11EdgeS000G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P05LogArgument q11EdgeS000G024082P05LogK q11EdgeS000G024082P05LogPositive q11EdgeS000G024082P05LogValue q11EdgeS000G024082P05LogK_exact q11EdgeS000G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05LogArgument = N3.frac (14662057840028599744465280372483475122151929) (6254415714387813047119909886623261506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6254415714387813047119909886623261506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254415714387813047119909886623261506249999 rfl
  have hInt7 : (0 : Int) * 6254415714387813047119909886623261506250000 < (14662057840028599744465280372483475122151929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14662057840028599744465280372483475122151928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P05LogPositive.lo = N3.frac (936756780923) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082P05LogPositive.hi = N3.frac (936756780925) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082P05LogValue.lo = N3.frac (936756780923) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082P05LogValue.hi = N3.frac (936756780925) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936756780923 : Int) * 1099511627776 = (936756780923 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082P05LogPositive.lo = q11EdgeS000G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936756780925 : Int) * 1099511627776 = (936756780925 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082P05LogPositive.hi = q11EdgeS000G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P05AtanMagnitude : Rat := ((3827594761784627957173 : Rat) / 107592655825000000000)
def q11EdgeS000G024082P05AtanReduced : Rat := ((107592655825000000000 : Rat) / 3827594761784627957173)
def q11EdgeS000G024082P05AtanRatio : Rat := ((107592655825000000000 : Rat) / 3827594761784627957173)
def q11EdgeS000G024082P05AtanDown : Rat := ((15453487569 : Rat) / 549755813888)
def q11EdgeS000G024082P05AtanUp : Rat := ((30906975139 : Rat) / 1099511627776)
def q11EdgeS000G024082P05AtanIndex : Nat := 0
theorem q11EdgeS000G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P05AtanArgument = q11EdgeS000G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P05AtanArgument = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt5 : (0 : Int) * 107592655825000000000 ≤ (3827594761784627957173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827594761784627957173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P05AtanMagnitude = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hInt8 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827594761784627957173 : Int) * 107592655825000000000 = (3827594761784627957173 : Int) * 107592655825000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P05AtanArgument = q11EdgeS000G024082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P05AtanMagnitude = q11EdgeS000G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P05AtanMagnitude = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt5 : (1 : Int) * 107592655825000000000 < (3827594761784627957173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3720002105959627957172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (107592655825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 107592655825000000000 * (3827594761784627957173 : Int) = (107592655825000000000 : Int) * 1 * (3827594761784627957173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P05AtanMagnitude) = N3.frac (107592655825000000000) (3827594761784627957173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P05AtanReduced = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hInt14 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (107592655825000000000 : Int) * 3827594761784627957173 = (107592655825000000000 : Int) * 3827594761784627957173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P05AtanMagnitude) = q11EdgeS000G024082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P05AtanIndex_exact : atIdx q11EdgeS000G024082P05AtanReduced = q11EdgeS000G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P05AtanReduced = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827594761784627957173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827594761784627957172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (107592655825000000000 : Int) * 8 < (1 : Int) * 3827594761784627957173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2966853515184627957172 rfl
  have hBridge13 : q11EdgeS000G024082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P05AtanIndex]
theorem q11EdgeS000G024082P05AtanRatio_exact : (q11EdgeS000G024082P05AtanReduced - (q11EdgeS000G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P05AtanReduced * ((q11EdgeS000G024082P05AtanIndex : Rat) / 4)) = q11EdgeS000G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P05AtanReduced = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((107592655825000000000 : Int) * 1 - (0 : Int) * 3827594761784627957173) * (3827594761784627957173 : Int) = (107592655825000000000 : Int) * 3827594761784627957173 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P05AtanReduced - ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (107592655825000000000) (3827594761784627957173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107592655825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827594761784627957173 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P05AtanReduced * ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P05AtanReduced * ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (107592655825000000000 : Int) * 1 * (3827594761784627957173 : Int) = (107592655825000000000 : Int) * 3827594761784627957173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P05AtanReduced - ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P05AtanReduced * ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (107592655825000000000) (3827594761784627957173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P05AtanRatio = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hInt35 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827594761784627957173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (107592655825000000000 : Int) * 3827594761784627957173 = (107592655825000000000 : Int) * 3827594761784627957173 := rfl
  have hBridge38 : ((q11EdgeS000G024082P05AtanReduced - ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P05AtanReduced * ((q11EdgeS000G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P05AtanDown_exact : rdn q11EdgeS000G024082P05AtanRatio = q11EdgeS000G024082P05AtanDown := by
  have hBridge1 : q11EdgeS000G024082P05AtanRatio = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hInt2 : 0 < (3827594761784627957173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30906975138 : Int) * 3827594761784627957173 ≤ (107592655825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2072149412274360235126 rfl
  have hInt4 : (107592655825000000000 : Int) * 1099511627776 < ((30906975138 : Int)+1) * 3827594761784627957173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755445349510267722046 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P05AtanRatio) = N3.frac (30906975138) 1099511627776 := root129_rdn_cert (30906975138 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30906975138 : Int) * 549755813888 = (15453487569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P05AtanRatio) = q11EdgeS000G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P05AtanUp_exact : rup q11EdgeS000G024082P05AtanRatio = q11EdgeS000G024082P05AtanUp := by
  have hBridge1 : q11EdgeS000G024082P05AtanRatio = N3.frac (107592655825000000000) (3827594761784627957173) := rfl
  have hInt2 : 0 < (3827594761784627957173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30906975139 : Int)-1) * 3827594761784627957173 < (107592655825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2072149412274360235125 rfl
  have hInt4 : (107592655825000000000 : Int) * 1099511627776 ≤ (30906975139 : Int) * 3827594761784627957173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755445349510267722047 rfl
  have hBridge5 : (rup q11EdgeS000G024082P05AtanRatio) = N3.frac (30906975139) 1099511627776 := root129_rup_cert (30906975139 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P05AtanUp = N3.frac (30906975139) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30906975139 : Int) * 1099511627776 = (30906975139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P05AtanRatio) = q11EdgeS000G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P05AtanH0 : Rat := ((970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G024082P05AtanH1 : Rat := ((3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G024082P05AtanH2 : Rat := ((2124538849875681344363595933996704395322341679370544923934195050614820413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G024082P05AtanH3 : Rat := ((1004165269289768495673020552608210353268791176391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G024082P05AtanH4 : Rat := ((3322396711437823092674135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P05AtanP1 : Rat := ((238810278045237529761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G024082P05AtanP2 : Rat := ((57030348900043658118561801214877360717121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G024082P05AtanP3 : Rat := ((13619433477836332313076639306643348997737725931043893539738081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G024082P05AtanP4 : Rat := ((3252460695660710885467796085025115861108908605978270944905314738597735075382528641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G024082P05AtanP5 : Rat := ((776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G024082P05AtanP6 : Rat := ((185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G024082P05AtanH6_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 6 0 = q11EdgeS000G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P05AtanH5_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 5 1 = q11EdgeS000G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238810278045237529761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH6)) = q11EdgeS000G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 5 0 q11EdgeS000G024082P05AtanH6 q11EdgeS000G024082P05AtanH5 q11EdgeS000G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d7a5261ef849bf3 : q11EdgeS000G024082P05AtanH4 = N3.frac (3322396711437823092674135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanH4_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 4 2 = q11EdgeS000G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH4 = N3.frac (3322396711437823092674135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d7a5261ef849bf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238810278045237529761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238810278045237529761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH5) = N3.frac (-238810278045237529761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238810278045237529761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322396711437823092674135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH5)) = N3.frac (3322396711437823092674135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322396711437823092674135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322396711437823092674135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH5)) = q11EdgeS000G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 4 1 q11EdgeS000G024082P05AtanH5 q11EdgeS000G024082P05AtanH4 q11EdgeS000G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf05851697d21ed5 : q11EdgeS000G024082P05AtanH3 = N3.frac (1004165269289768495673020552608210353268791176391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanH3_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 3 3 = q11EdgeS000G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH3 = N3.frac (1004165269289768495673020552608210353268791176391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf05851697d21ed5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH4 = N3.frac (3322396711437823092674135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d7a5261ef849bf3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238810278045237529761 : Int) * (3322396711437823092674135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-88158053603894370287538554890603249237492415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH4) = N3.frac (-88158053603894370287538554890603249237492415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-88158053603894370287538554890603249237492415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004165269289768495673020552608210353268791176391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH4)) = N3.frac (1004165269289768495673020552608210353268791176391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004165269289768495673020552608210353268791176391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004165269289768495673020552608210353268791176391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH4)) = q11EdgeS000G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 3 2 q11EdgeS000G024082P05AtanH4 q11EdgeS000G024082P05AtanH3 q11EdgeS000G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fe2d8fb01e792a7b : q11EdgeS000G024082P05AtanH2 = N3.frac (2124538849875681344363595933996704395322341679370544923934195050614820413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanH2_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 2 4 = q11EdgeS000G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH2 = N3.frac (2124538849875681344363595933996704395322341679370544923934195050614820413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe2d8fb01e792a7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH3 = N3.frac (1004165269289768495673020552608210353268791176391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf05851697d21ed5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-238810278045237529761 : Int) * (1004165269289768495673020552608210353268791176391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-239804987162460433261774316923888806519976811586827011172482063072551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH3) = N3.frac (-239804987162460433261774316923888806519976811586827011172482063072551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-239804987162460433261774316923888806519976811586827011172482063072551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124538849875681344363595933996704395322341679370544923934195050614820413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH3)) = N3.frac (2124538849875681344363595933996704395322341679370544923934195050614820413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124538849875681344363595933996704395322341679370544923934195050614820413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124538849875681344363595933996704395322341679370544923934195050614820413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH3)) = q11EdgeS000G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 2 3 q11EdgeS000G024082P05AtanH3 q11EdgeS000G024082P05AtanH2 q11EdgeS000G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9fc4de5878da063 : q11EdgeS000G024082P05AtanH1 = N3.frac (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanH1_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 1 5 = q11EdgeS000G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH1 = N3.frac (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a9fc4de5878da063
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH2 = N3.frac (2124538849875681344363595933996704395322341679370544923934195050614820413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe2d8fb01e792a7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238810278045237529761 : Int) * (2124538849875681344363595933996704395322341679370544923934195050614820413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-507361713456720616736535924043223288399904822820780639204949719486809963556371653780757811293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH2) = N3.frac (-507361713456720616736535924043223288399904822820780639204949719486809963556371653780757811293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-507361713456720616736535924043223288399904822820780639204949719486809963556371653780757811293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH2)) = N3.frac (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH2)) = q11EdgeS000G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 1 4 q11EdgeS000G024082P05AtanH2 q11EdgeS000G024082P05AtanH1 q11EdgeS000G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92a385f1c9377f10 : q11EdgeS000G024082P05AtanH0 = N3.frac (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanH0_exact : hsum (-q11EdgeS000G024082P05AtanDown ^ 2) 0 6 = q11EdgeS000G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge8 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (-238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P05AtanH0 = N3.frac (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92a385f1c9377f10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P05AtanH1 = N3.frac (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a9fc4de5878da063
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238810278045237529761 : Int) * (3210802168100061016751678505021923314986523883606972487885553193855424704584122337221628052623081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-255590852837409020621180278607376626288082192938994464689636102785410930026261835714275203405881626636642366951004547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH1) = N3.frac (-255590852837409020621180278607376626288082192938994464689636102785410930026261835714275203405881626636642366951004547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-255590852837409020621180278607376626288082192938994464689636102785410930026261835714275203405881626636642366951004547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH1)) = N3.frac (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P05AtanDown ^ 2)) * q11EdgeS000G024082P05AtanH1)) = q11EdgeS000G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P05AtanDown ^ 2) 0 5 q11EdgeS000G024082P05AtanH1 q11EdgeS000G024082P05AtanH0 q11EdgeS000G024082P05AtanH1_exact hBridge33
theorem q11EdgeS000G024082P05AtanP0_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9eb29a41da63f1c : q11EdgeS000G024082P05AtanP1 = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP1_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP1 = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9eb29a41da63f1c
  have hBridge2 : q11EdgeS000G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP0 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238810278045237529761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238810278045237529761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP0 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 0 q11EdgeS000G024082P05AtanP0 q11EdgeS000G024082P05AtanP1 q11EdgeS000G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28b9800ffe0bc925 : q11EdgeS000G024082P05AtanP2 = N3.frac (57030348900043658118561801214877360717121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP2_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP2 = N3.frac (57030348900043658118561801214877360717121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28b9800ffe0bc925
  have hBridge2 : q11EdgeS000G024082P05AtanP1 = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9eb29a41da63f1c
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238810278045237529761 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57030348900043658118561801214877360717121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP1 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (57030348900043658118561801214877360717121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57030348900043658118561801214877360717121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57030348900043658118561801214877360717121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP1 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 1 q11EdgeS000G024082P05AtanP1 q11EdgeS000G024082P05AtanP2 q11EdgeS000G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ed3086f68566344 : q11EdgeS000G024082P05AtanP3 = N3.frac (13619433477836332313076639306643348997737725931043893539738081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP3_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP3 = N3.frac (13619433477836332313076639306643348997737725931043893539738081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ed3086f68566344
  have hBridge2 : q11EdgeS000G024082P05AtanP2 = N3.frac (57030348900043658118561801214877360717121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28b9800ffe0bc925
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57030348900043658118561801214877360717121 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13619433477836332313076639306643348997737725931043893539738081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP2 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (13619433477836332313076639306643348997737725931043893539738081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13619433477836332313076639306643348997737725931043893539738081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13619433477836332313076639306643348997737725931043893539738081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP2 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 2 q11EdgeS000G024082P05AtanP2 q11EdgeS000G024082P05AtanP3 q11EdgeS000G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19ae327c26c55e9a : q11EdgeS000G024082P05AtanP4 = N3.frac (3252460695660710885467796085025115861108908605978270944905314738597735075382528641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP4_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP4 = N3.frac (3252460695660710885467796085025115861108908605978270944905314738597735075382528641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_19ae327c26c55e9a
  have hBridge2 : q11EdgeS000G024082P05AtanP3 = N3.frac (13619433477836332313076639306643348997737725931043893539738081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ed3086f68566344
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13619433477836332313076639306643348997737725931043893539738081 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3252460695660710885467796085025115861108908605978270944905314738597735075382528641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP3 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (3252460695660710885467796085025115861108908605978270944905314738597735075382528641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3252460695660710885467796085025115861108908605978270944905314738597735075382528641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3252460695660710885467796085025115861108908605978270944905314738597735075382528641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP3 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 3 q11EdgeS000G024082P05AtanP3 q11EdgeS000G024082P05AtanP4 q11EdgeS000G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47f93d8e845635d6 : q11EdgeS000G024082P05AtanP5 = N3.frac (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP5_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP5 = N3.frac (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47f93d8e845635d6
  have hBridge2 : q11EdgeS000G024082P05AtanP4 = N3.frac (3252460695660710885467796085025115861108908605978270944905314738597735075382528641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_19ae327c26c55e9a
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3252460695660710885467796085025115861108908605978270944905314738597735075382528641 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP4 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP4 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 4 q11EdgeS000G024082P05AtanP4 q11EdgeS000G024082P05AtanP5 q11EdgeS000G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee89dc55d9ea5830 : q11EdgeS000G024082P05AtanP6 = N3.frac (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanP6_exact : (q11EdgeS000G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P05AtanP6 = N3.frac (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee89dc55d9ea5830
  have hBridge2 : q11EdgeS000G024082P05AtanP5 = N3.frac (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47f93d8e845635d6
  have hBridge3 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15453487569 : Int) * (15453487569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238810278045237529761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P05AtanDown ^ 2) = (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanDown) := pow_two q11EdgeS000G024082P05AtanDown
  have hBridge10 : (q11EdgeS000G024082P05AtanDown ^ 2) = N3.frac (238810278045237529761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776721043061941047752624715351925643577030817669650741837331950791498210336839596979982915856672384801 : Int) * (238810278045237529761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P05AtanP5 * (q11EdgeS000G024082P05AtanDown ^ 2)) = N3.frac (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P05AtanP5 * (q11EdgeS000G024082P05AtanDown ^ 2)) = q11EdgeS000G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P05AtanDown ^ 2) 5 q11EdgeS000G024082P05AtanP5 q11EdgeS000G024082P05AtanP6 q11EdgeS000G024082P05AtanP5_exact hBridge19
def q11EdgeS000G024082P05AtanSeries : QI := ⟨((4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Rat) / (385 * 2 ^ 507)), ((4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G024082P05AtanShifted : QI := ⟨((4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Rat) / (385 * 2 ^ 507)), ((4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G024082P05AtanPositive : QI := ⟨((4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS000G024082P05AtanValue : QI := ⟨((424052496909 : Rat) / 274877906944), ((848104993819 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8d7609b0efe52695 : q11EdgeS000G024082P05AtanSeries.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53ce3e9bfd277e58 : q11EdgeS000G024082P05AtanSeries.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanSeries_exact : atser q11EdgeS000G024082P05AtanRatio = q11EdgeS000G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P05AtanRatio q11EdgeS000G024082P05AtanDown q11EdgeS000G024082P05AtanUp q11EdgeS000G024082P05AtanH0 q11EdgeS000G024082P05AtanP6 q11EdgeS000G024082P05AtanSeries
    q11EdgeS000G024082P05AtanDown_exact q11EdgeS000G024082P05AtanUp_exact q11EdgeS000G024082P05AtanH0_exact q11EdgeS000G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05AtanDown = N3.frac (15453487569) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082P05AtanUp = N3.frac (30906975139) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P05AtanH0 = N3.frac (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92a385f1c9377f10
  have hBridge7 : q11EdgeS000G024082P05AtanP6 = N3.frac (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee89dc55d9ea5830
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15453487569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15453487569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15453487569 : Int) * (970609841826322558769934367788931267530876693431329611433556313377829173519665007629533245316958439762838671314208941693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (14999307125012131918935452683572123358583816305612876105430062758245751533191687172447282163777844713764662715306604773521421314317 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) = N3.frac (14999307125012131918935452683572123358583816305612876105430062758245751533191687172447282163777844713764662715306604773521421314317) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15453487569 : Int) * (185488968257209054134925104217001113504556533872231615931424464047142039591809725592088699674047763246587560495862081562561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2866451465149415712708313146763456186001822421052258711085050311614996938809337428650643885158271461243395947792840153365500509304209 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) = N3.frac (2866451465149415712708313146763456186001822421052258711085050311614996938809337428650643885158271461243395947792840153365500509304209) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2866451465149415712708313146763456186001822421052258711085050311614996938809337428650643885158271461243395947792840153365500509304209 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (220496266549955054823716395904881245077063263157866054698850023970384379908410571434664914242943958557184303676372319489653885331093 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat)) = N3.frac (220496266549955054823716395904881245077063263157866054698850023970384379908410571434664914242943958557184303676372319489653885331093) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((14999307125012131918935452683572123358583816305612876105430062758245751533191687172447282163777844713764662715306604773521421314317 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (220496266549955054823716395904881245077063263157866054698850023970384379908410571434664914242943958557184303676372319489653885331093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) - ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat))) = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((14999307125012131918935452683572123358583816305612876105430062758245751533191687172447282163777844713764662715306604773521421314317 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (220496266549955054823716395904881245077063263157866054698850023970384379908410571434664914242943958557184303676372319489653885331093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (4533262414939209681196330020934251843369918460172205567669776265093513171066855772019702218599754202552497689876089762950431927613658552226995571406751253 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) + ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat))) = N3.frac (4533262414939209681196330020934251843369918460172205567669776265093513171066855772019702218599754202552497689876089762950431927613658552226995571406751253) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30906975139 : Int) * 549755813888 - (15453487569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G024082P05AtanUp - q11EdgeS000G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((4533262414939209681196330020934251843369918460172205567669776265093513171066855772019702218599754202552497689876089762950431927613658552226995571406751253 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) + ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P05AtanUp - q11EdgeS000G024082P05AtanDown)) = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P05AtanSeries.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d7609b0efe52695
  have hBridge52 : q11EdgeS000G024082P05AtanSeries.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53ce3e9bfd277e58
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) - ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat))) = q11EdgeS000G024082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanH0) + ((q11EdgeS000G024082P05AtanDown * q11EdgeS000G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P05AtanUp - q11EdgeS000G024082P05AtanDown)) = q11EdgeS000G024082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bbdc35d41a5c896b : q11EdgeS000G024082P05AtanShifted.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e6ebbece80b39d9 : q11EdgeS000G024082P05AtanShifted.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanShifted_exact : atanS q11EdgeS000G024082P05AtanReduced = q11EdgeS000G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P05AtanReduced q11EdgeS000G024082P05AtanRatio q11EdgeS000G024082P05AtanIndex q11EdgeS000G024082P05AtanSeries q11EdgeS000G024082P05AtanShifted
    q11EdgeS000G024082P05AtanIndex_exact q11EdgeS000G024082P05AtanRatio_exact q11EdgeS000G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05AtanSeries.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d7609b0efe52695
  have hBridge5 : q11EdgeS000G024082P05AtanSeries.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53ce3e9bfd277e58
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P05AtanSeries.lo) = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P05AtanSeries.hi) = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P05AtanShifted.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbdc35d41a5c896b
  have hBridge17 : q11EdgeS000G024082P05AtanShifted.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e6ebbece80b39d9
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P05AtanSeries.lo) = q11EdgeS000G024082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P05AtanSeries.hi) = q11EdgeS000G024082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f01c187f05b3359b : q11EdgeS000G024082P05AtanPositive.lo = N3.frac (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68b2f699a57c6ac3 : q11EdgeS000G024082P05AtanPositive.hi = N3.frac (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P05AtanPositive_exact : atanP q11EdgeS000G024082P05AtanMagnitude = q11EdgeS000G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P05AtanMagnitude q11EdgeS000G024082P05AtanReduced q11EdgeS000G024082P05AtanShifted q11EdgeS000G024082P05AtanPositive
    q11EdgeS000G024082P05AtanReduced_exact q11EdgeS000G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05AtanMagnitude = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt7 : (1 : Int) * 107592655825000000000 < (3827594761784627957173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3720002105959627957172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P05AtanShifted.lo = N3.frac (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbdc35d41a5c896b
  have hBridge24 : q11EdgeS000G024082P05AtanShifted.hi = N3.frac (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e6ebbece80b39d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (4533262415085922717313475651925696537397063116875478307528908820401225015482843091287965129213318393187195493696467371407675769143779093076180872901248533 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P05AtanShifted.hi) = N3.frac (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (4533262414939209681026547895690786451155656835325447008960437552461956308948741253562506246070278062547805705909022914861400013782851866219962079701809643 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P05AtanShifted.lo) = N3.frac (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P05AtanPositive.lo = N3.frac (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f01c187f05b3359b
  have hBridge46 : q11EdgeS000G024082P05AtanPositive.hi = N3.frac (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68b2f699a57c6ac3
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P05AtanShifted.hi) = q11EdgeS000G024082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P05AtanShifted.lo) = q11EdgeS000G024082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P05AtanValue_exact : atanI q11EdgeS000G024082P05AtanArgument = q11EdgeS000G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P05AtanArgument q11EdgeS000G024082P05AtanMagnitude q11EdgeS000G024082P05AtanPositive q11EdgeS000G024082P05AtanValue
    q11EdgeS000G024082P05AtanMagnitude_exact q11EdgeS000G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05AtanArgument = N3.frac (3827594761784627957173) (107592655825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107592655825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107592655824999999999 rfl
  have hInt7 : (0 : Int) * 107592655825000000000 ≤ (3827594761784627957173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827594761784627957173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P05AtanPositive.lo = N3.frac (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f01c187f05b3359b
  have hBridge10 : q11EdgeS000G024082P05AtanPositive.hi = N3.frac (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68b2f699a57c6ac3
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1696209987636 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 512724271854388897041408493361557797632403484119854823005682050378537161083274582374081227964075338192607247770150829241254840661323129059945326967388596087190284402688 rfl
  have hInt13 : (4746553748671113220025693973703042630251732462232285692282697734042763772058882342225804075084245723805883108369674891021988588447022222572910221785061347202180503332863 : Int) * 1099511627776 < ((1696209987636 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2564071099337053046208293736322586913313414845290740743281103049028229224697486412816492467215302348582518175543107538284498684168183404937934270498211403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P05AtanPositive.lo) = N3.frac (1696209987636) 1099511627776 := root129_rdn_cert (1696209987636 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1696209987638 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 512724292329839566789070173206193317275250420615814401285733944173776110631907468087265200025260328387453017270303502050902706595014719451264210268771001796497785225215 rfl
  have hInt17 : (4746553748673911549132854374132205980223745100760124432243838402303038275207205111978770884368020140557031857502528346391332426839851317046804148886432064267006327101441 : Int) * 1099511627776 ≤ (1696209987638 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2564071078861602376460632056477951393670567908794781165001051155232990275148853527103308495154117358387672406042954865474850818234491814546615387196828998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS000G024082P05AtanPositive.hi) = N3.frac (1696209987638) 1099511627776 := root129_rup_cert (1696209987638 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P05AtanValue.lo = N3.frac (424052496909) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G024082P05AtanValue.hi = N3.frac (848104993819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696209987636 : Int) * 274877906944 = (424052496909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P05AtanPositive.lo) = q11EdgeS000G024082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696209987638 : Int) * 549755813888 = (848104993819 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P05AtanPositive.hi) = q11EdgeS000G024082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P05 : EV := ⟨⟨((-13952712823 : Rat) / 17179869184), ((-892973620669 : Rat) / 1099511627776)⟩, ⟨((936756780923 : Rat) / 2199023255552), ((936756780925 : Rat) / 2199023255552)⟩, ⟨((424052496909 : Rat) / 274877906944), ((848104993819 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G024082P05AtU_exact : edge q11EdgeS000G024082P05U q11EdgeS000G024082Y = q11EdgeS000G024082P05 := by
  refine q11Edge082_exact q11EdgeS000G024082P05U q11EdgeS000G024082Y q11EdgeS000G024082P05LogArgument q11EdgeS000G024082P05AtanArgument q11EdgeS000G024082P05LogValue q11EdgeS000G024082P05AtanValue q11EdgeS000G024082P05
    q11EdgeS000G024082P05LogArgument_exact q11EdgeS000G024082P05AtanArgument_exact q11EdgeS000G024082P05LogValue_exact q11EdgeS000G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P05U = N3.frac (3827594761784627957173) (2500882986944373822500) := rfl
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
  have hInt18 : (0 : Int) * 2500882986944373822500 ≤ (3827594761784627957173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827594761784627957173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P05LogValue.lo = N3.frac (936756780923) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082P05LogValue.hi = N3.frac (936756780925) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936756780923 : Int) * (2199023255552 : Int) = (936756780923 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) = N3.frac (936756780923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936756780925 : Int) * (2199023255552 : Int) = (936756780925 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) = N3.frac (936756780925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P05AtanValue.lo = N3.frac (424052496909) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G024082P05AtanValue.hi = N3.frac (848104993819) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936756780923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262266474629 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262266474629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827594761784627957173 : Int) * (-1262266474629 : Int) * (5499499847705026835884036587520000 : Int) = (-4831444546266309384065116703063817 : Int) * 2500882986944373822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4831444546266309384065116703063817) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (424052496909 : Int) * (2148242128009776107767201792 : Int) = (142577919848943479202890625 : Int) * 1000353194777749529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.lo) = N3.frac (142577919848943479202890625) (2148242128009776107767201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4831444546266309384065116703063817 : Int) * 2148242128009776107767201792 + (142577919848943479202890625 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-4466445071453014077305716703063817 : Int) * 5499499847705026835884036587520000 * 2148242128009776107767201792 := rfl
  have hBridge57 : ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.lo)) = N3.frac (-4466445071453014077305716703063817) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936756780925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262266474627 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262266474627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500882986944373822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827594761784627957173 : Int) * (-1262266474627 : Int) * (5499499847705026835884036587520000 : Int) = (-4831444546258654194541547447149471 : Int) * 2500882986944373822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4831444546258654194541547447149471) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (848104993819 : Int) * (4296484256019552215534403584 : Int) = (285155839698223185455234375 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.hi) = N3.frac (285155839698223185455234375) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4831444546258654194541547447149471 : Int) * 4296484256019552215534403584 + (285155839698223185455234375 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-4466445071444928517158847447149471 : Int) * 5499499847705026835884036587520000 * 4296484256019552215534403584 := rfl
  have hBridge77 : ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.hi)) = N3.frac (-4466445071444928517158847447149471) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-892973620672 : Int) * 5499499847705026835884036587520000 ≤ (-4466445071453014077305716703063817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4874265854440812908244333135659008 rfl
  have hInt80 : (-4466445071453014077305716703063817 : Int) * 1099511627776 < ((-892973620672 : Int)+1) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625233993264213927639703451860991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.lo))) = N3.frac (-892973620672) 1099511627776 := root129_rdn_cert (-892973620672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-892973620669 : Int)-1) * 5499499847705026835884036587520000 < (-4466445071444928517158847447149471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765433557595728437108745651093503 rfl
  have hInt84 : (-4466445071444928517158847447149471 : Int) * 1099511627776 ≤ (-892973620669 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2734066290109298398775290936426496 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.hi))) = N3.frac (-892973620669) 1099511627776 := root129_rup_cert (-892973620669 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P05.g.lo = N3.frac (-13952712823) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-892973620672 : Int) * 17179869184 = (-13952712823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.lo))) = q11EdgeS000G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P05.g.hi = N3.frac (-892973620669) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-892973620669 : Int) * 1099511627776 = (-892973620669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P05AtanValue.hi))) = q11EdgeS000G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P05.l.lo = N3.frac (936756780923) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936756780923 : Int) * 2199023255552 = (936756780923 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.lo) = q11EdgeS000G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P05.l.hi = N3.frac (936756780925) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936756780925 : Int) * 2199023255552 = (936756780925 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P05LogValue.hi) = q11EdgeS000G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P05.a.lo = N3.frac (424052496909) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424052496909 : Int) * 274877906944 = (424052496909 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G024082P05AtanValue.lo = q11EdgeS000G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P05.a.hi = N3.frac (848104993819) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848104993819 : Int) * 549755813888 = (848104993819 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G024082P05AtanValue.hi = q11EdgeS000G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P05_exact : edge (q11EdgeS000G024082X - pinnedEdge 5) q11EdgeS000G024082Y = q11EdgeS000G024082P05 := by
  rw [q11EdgeS000G024082P05U_exact]
  exact q11EdgeS000G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
