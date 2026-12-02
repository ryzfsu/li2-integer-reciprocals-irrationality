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
def q11EdgeS000G024082E0U : Rat := ((12031734750721910103721 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082E0LogArgument : Rat := ((144808945830079131888875774207354464978045841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082E0AtanArgument : Rat := ((12031734750721910103721 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082E0U_exact : q11EdgeS000G024082X = q11EdgeS000G024082E0U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082E0U = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031734750721910103721 : Int) * 5001765973888747645000 = (12031734750721910103721 : Int) * 5001765973888747645000 := rfl
  have hBridge6 : q11EdgeS000G024082X = q11EdgeS000G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G024082E0LogArgument_exact : q11EdgeS000G024082E0U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082E0LogArgument := by
  have hBridge1 : q11EdgeS000G024082E0U = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031734750721910103721 : Int) * (12031734750721910103721 : Int) * (25017662857551252188479639546493046025000000 : Int) = (144762641111729224263153274207354464978045841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082E0U * q11EdgeS000G024082E0U) = N3.frac (144762641111729224263153274207354464978045841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0U ^ 2) = (q11EdgeS000G024082E0U * q11EdgeS000G024082E0U) := pow_two q11EdgeS000G024082E0U
  have hBridge8 : (q11EdgeS000G024082E0U ^ 2) = N3.frac (144762641111729224263153274207354464978045841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144762641111729224263153274207354464978045841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082E0U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082E0LogArgument = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 = (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082E0U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082E0AtanArgument_exact : q11EdgeS000G024082E0U / q11EdgeS000G024082Y = q11EdgeS000G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G024082E0U = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031734750721910103721 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (12031734750721910103721 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082E0U / q11EdgeS000G024082Y) = N3.frac (12031734750721910103721) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082E0AtanArgument = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031734750721910103721 : Int) * 215185311650000000000 = (12031734750721910103721 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082E0U / q11EdgeS000G024082Y) = q11EdgeS000G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082E0LogK : Int := 3
def q11EdgeS000G024082E0LogDown : Rat := ((99441692863 : Rat) / 137438953472)
def q11EdgeS000G024082E0LogUp : Rat := ((795533542905 : Rat) / 1099511627776)
def q11EdgeS000G024082E0LogY : Rat := ((-37997260609 : Rat) / 236880646335)
theorem q11EdgeS000G024082E0LogK_exact : logRed q11EdgeS000G024082E0LogArgument = q11EdgeS000G024082E0LogK := by
  have hBridge1 : q11EdgeS000G024082E0LogArgument = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11042925895587304757723452953105420439515761 : Int) * 144808945830079131888875774207354464978045841 + (-63919418329558648230575401987601924570848884 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082E0LogArgument.num = (144808945830079131888875774207354464978045841 : Int) ∧ q11EdgeS000G024082E0LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (11042925895587304757723452953105420439515761) (-63919418329558648230575401987601924570848884) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144808945830079131888875774207354464978045841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144808945830079131888875774207354464978045841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144808945830079131888875774207354464978045841 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (144808945830079131888875774207354464978045841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082E0LogArgument / pow2z (2 : Int)) = N3.frac (144808945830079131888875774207354464978045841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100070651430205008753918558185972184100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100070651430205008753918558185972184099999999 rfl
  have hInt41 : (4 : Int) * 100070651430205008753918558185972184100000000 < (144808945830079131888875774207354464978045841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34144231769417360650953089878174658534137522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144808945830079131888875774207354464978045841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G024082E0LogDown_exact : rdn (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK) = q11EdgeS000G024082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogArgument = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200141302860410017507837116371944368200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144808945830079131888875774207354464978045841 : Int) * 1 * (200141302860410017507837116371944368200000000 : Int) = (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK) = N3.frac (144808945830079131888875774207354464978045841) (200141302860410017507837116371944368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200141302860410017507837116371944368200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795533542904 : Int) * 200141302860410017507837116371944368200000000 ≤ (144808945830079131888875774207354464978045841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192463219924462271856698077296893488656879616 rfl
  have hInt18 : (144808945830079131888875774207354464978045841 : Int) * 1099511627776 < ((795533542904 : Int)+1) * 200141302860410017507837116371944368200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7678082935947745651139039075050879543120383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK)) = N3.frac (795533542904) 1099511627776 := root129_rdn_cert (795533542904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082E0LogDown = N3.frac (99441692863) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795533542904 : Int) * 137438953472 = (99441692863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK)) = q11EdgeS000G024082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082E0LogUp_exact : rup (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK) = q11EdgeS000G024082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogArgument = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200141302860410017507837116371944368200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144808945830079131888875774207354464978045841 : Int) * 1 * (200141302860410017507837116371944368200000000 : Int) = (144808945830079131888875774207354464978045841 : Int) * 25017662857551252188479639546493046025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK) = N3.frac (144808945830079131888875774207354464978045841) (200141302860410017507837116371944368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200141302860410017507837116371944368200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795533542905 : Int)-1) * 200141302860410017507837116371944368200000000 < (144808945830079131888875774207354464978045841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192463219924462271856698077296893488656879615 rfl
  have hInt18 : (144808945830079131888875774207354464978045841 : Int) * 1099511627776 ≤ (795533542905 : Int) * 200141302860410017507837116371944368200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7678082935947745651139039075050879543120384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK)) = N3.frac (795533542905) 1099511627776 := root129_rup_cert (795533542905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082E0LogUp = N3.frac (795533542905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795533542905 : Int) * 1099511627776 = (795533542905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082E0LogArgument / pow2z q11EdgeS000G024082E0LogK)) = q11EdgeS000G024082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082E0LogY_exact : logCoordinate q11EdgeS000G024082E0LogDown = q11EdgeS000G024082E0LogY := by
  have hBridge1 : q11EdgeS000G024082E0LogDown = N3.frac (99441692863) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((99441692863 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37997260609 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082E0LogDown - (1 : Rat)) = N3.frac (-37997260609) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((99441692863 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (236880646335 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082E0LogDown + (1 : Rat)) = N3.frac (236880646335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37997260609 : Int) * 137438953472 * (236880646335 : Int) = (-37997260609 : Int) * 137438953472 * (236880646335 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082E0LogDown - (1 : Rat)) / (q11EdgeS000G024082E0LogDown + (1 : Rat))) = N3.frac (-37997260609) (236880646335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082E0LogDown = ((q11EdgeS000G024082E0LogDown - (1 : Rat)) / (q11EdgeS000G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082E0LogDown = N3.frac (-37997260609) (236880646335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt23 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37997260609 : Int) * 236880646335 = (-37997260609 : Int) * 236880646335 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082E0LogDown = q11EdgeS000G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082E0LogH0 : Rat := ((561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516 : Rat) / 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625)
def q11EdgeS000G024082E0LogH1 : Rat := ((3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211 : Rat) / 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625)
def q11EdgeS000G024082E0LogH2 : Rat := ((35997882211939159458242610862343349724872947495018612871501245097056 : Rat) / 176675966668038362228744650643288807842544604098427501319608258890625)
def q11EdgeS000G024082E0LogH3 : Rat := ((3212943932788296051022464331933917761307428357 : Rat) / 22040241936972910932451118825950925933504154375)
def q11EdgeS000G024082E0LogH4 : Rat := ((6365969424374295007196 : Rat) / 56112440608087348932225)
def q11EdgeS000G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082E0LogP1 : Rat := ((1443791813788263050881 : Rat) / 56112440608087348932225)
def q11EdgeS000G024082E0LogP2 : Rat := ((2084534801562002448326139111890221994876161 : Rat) / 3148605990996130133207302689421560847643450625)
def q11EdgeS000G024082E0LogP3 : Rat := ((3009634282051960509126119177847347438992935413103345619636947841 : Rat) / 176675966668038362228744650643288807842544604098427501319608258890625)
def q11EdgeS000G024082E0LogP4 : Rat := ((4345285338923136924881929105329375942518070636630156619479866607427033621737726097921 : Rat) / 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625)
def q11EdgeS000G024082E0LogP5 : Rat := ((6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401 : Rat) / 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625)
def q11EdgeS000G024082E0LogP6 : Rat := ((9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281 : Rat) / 31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625)
theorem q11EdgeS000G024082E0LogH6_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 6 0 = q11EdgeS000G024082E0LogH6 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082E0LogH5_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 5 1 = q11EdgeS000G024082E0LogH5 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56112440608087348932225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH6)) = q11EdgeS000G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 5 0 q11EdgeS000G024082E0LogH6 q11EdgeS000G024082E0LogH5 q11EdgeS000G024082E0LogH6_exact hBridge32
theorem q11EdgeS000G024082E0LogH4_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 4 2 = q11EdgeS000G024082E0LogH4 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH4 = N3.frac (6365969424374295007196) (56112440608087348932225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (1 : Int) * (56112440608087348932225 : Int) = (131253801253478459171 : Int) * 56112440608087348932225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH5) = N3.frac (131253801253478459171) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56112440608087348932225 + (131253801253478459171 : Int) * 9) * (56112440608087348932225 : Int) = (6365969424374295007196 : Int) * 9 * 56112440608087348932225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH5)) = N3.frac (6365969424374295007196) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6365969424374295007196 : Int) * 56112440608087348932225 = (6365969424374295007196 : Int) * 56112440608087348932225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH5)) = q11EdgeS000G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 4 1 q11EdgeS000G024082E0LogH5 q11EdgeS000G024082E0LogH4 q11EdgeS000G024082E0LogH5_exact hBridge32
theorem q11EdgeS000G024082E0LogH3_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 3 3 = q11EdgeS000G024082E0LogH3 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH3 = N3.frac (3212943932788296051022464331933917761307428357) (22040241936972910932451118825950925933504154375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH4 = N3.frac (6365969424374295007196) (56112440608087348932225) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (6365969424374295007196 : Int) * (3148605990996130133207302689421560847643450625 : Int) = (9191134541737988259308806073193844809139676 : Int) * 56112440608087348932225 * 56112440608087348932225 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH4) = N3.frac (9191134541737988259308806073193844809139676) (3148605990996130133207302689421560847643450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22040241936972910932451118825950925933504154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3148605990996130133207302689421560847643450625 + (9191134541737988259308806073193844809139676 : Int) * 7) * (22040241936972910932451118825950925933504154375 : Int) = (3212943932788296051022464331933917761307428357 : Int) * 7 * 3148605990996130133207302689421560847643450625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH4)) = N3.frac (3212943932788296051022464331933917761307428357) (22040241936972910932451118825950925933504154375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22040241936972910932451118825950925933504154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22040241936972910932451118825950925933504154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3212943932788296051022464331933917761307428357 : Int) * 22040241936972910932451118825950925933504154375 = (3212943932788296051022464331933917761307428357 : Int) * 22040241936972910932451118825950925933504154375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH4)) = q11EdgeS000G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 3 2 q11EdgeS000G024082E0LogH4 q11EdgeS000G024082E0LogH3 q11EdgeS000G024082E0LogH4_exact hBridge32
theorem q11EdgeS000G024082E0LogH2_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 2 4 = q11EdgeS000G024082E0LogH2 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH2 = N3.frac (35997882211939159458242610862343349724872947495018612871501245097056) (176675966668038362228744650643288807842544604098427501319608258890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH3 = N3.frac (3212943932788296051022464331933917761307428357) (22040241936972910932451118825950925933504154375) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22040241936972910932451118825950925933504154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (3212943932788296051022464331933917761307428357 : Int) * (176675966668038362228744650643288807842544604098427501319608258890625 : Int) = (662688878331487012493680733685588156364026675333112607579593318931 : Int) * 56112440608087348932225 * 22040241936972910932451118825950925933504154375 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH3) = N3.frac (662688878331487012493680733685588156364026675333112607579593318931) (176675966668038362228744650643288807842544604098427501319608258890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 + (662688878331487012493680733685588156364026675333112607579593318931 : Int) * 5) * (176675966668038362228744650643288807842544604098427501319608258890625 : Int) = (35997882211939159458242610862343349724872947495018612871501245097056 : Int) * 5 * 176675966668038362228744650643288807842544604098427501319608258890625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH3)) = N3.frac (35997882211939159458242610862343349724872947495018612871501245097056) (176675966668038362228744650643288807842544604098427501319608258890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35997882211939159458242610862343349724872947495018612871501245097056 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 = (35997882211939159458242610862343349724872947495018612871501245097056 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH3)) = q11EdgeS000G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 2 3 q11EdgeS000G024082E0LogH3 q11EdgeS000G024082E0LogH2 q11EdgeS000G024082E0LogH3_exact hBridge32
theorem q11EdgeS000G024082E0LogH1_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 1 5 = q11EdgeS000G024082E0LogH1 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH1 = N3.frac (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH2 = N3.frac (35997882211939159458242610862343349724872947495018612871501245097056) (176675966668038362228744650643288807842544604098427501319608258890625) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (35997882211939159458242610862343349724872947495018612871501245097056 : Int) * (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) = (51973447651311889737550239408505265888793003229556233109016217022406070681323505511306336 : Int) * 56112440608087348932225 * 176675966668038362228744650643288807842544604098427501319608258890625 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH2) = N3.frac (51973447651311889737550239408505265888793003229556233109016217022406070681323505511306336) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 + (51973447651311889737550239408505265888793003229556233109016217022406070681323505511306336 : Int) * 3) * (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) = (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211 : Int) * 3 * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH2)) = N3.frac (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 = (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH2)) = q11EdgeS000G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 1 4 q11EdgeS000G024082E0LogH2 q11EdgeS000G024082E0LogH1 q11EdgeS000G024082E0LogH2_exact hBridge32
theorem q11EdgeS000G024082E0LogH0_exact : hsum (q11EdgeS000G024082E0LogY ^ 2) 0 6 = q11EdgeS000G024082E0LogH0 := by
  have hBridge1 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt2 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge6 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge8 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E0LogH0 = N3.frac (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E0LogH1 = N3.frac (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := rfl
  have hInt19 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1443791813788263050881 : Int) * (3356546676496886126225649426606928879319386553159964910137447234978514684137785991115603211 : Int) * (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) = (4846154614124405432677793628098300367487321372020732527826967653873315894347738061323107894927759290865499978891 : Int) * 56112440608087348932225 * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 := rfl
  have hBridge23 : ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH1) = N3.frac (4846154614124405432677793628098300367487321372020732527826967653873315894347738061323107894927759290865499978891) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 + (4846154614124405432677793628098300367487321372020732527826967653873315894347738061323107894927759290865499978891 : Int) * 1) * (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) = (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516 : Int) * 1 * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH1)) = N3.frac (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 = (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082E0LogY ^ 2) * q11EdgeS000G024082E0LogH1)) = q11EdgeS000G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 0 5 q11EdgeS000G024082E0LogH1 q11EdgeS000G024082E0LogH0 q11EdgeS000G024082E0LogH1_exact hBridge32
theorem q11EdgeS000G024082E0LogP0_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082E0LogP0 := by
  have hBridge1 : q11EdgeS000G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082E0LogP1_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082E0LogP1 := by
  have hBridge1 : q11EdgeS000G024082E0LogP1 = N3.frac (1443791813788263050881) (56112440608087348932225) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1443791813788263050881 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 1 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP0 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1443791813788263050881 : Int) * 56112440608087348932225 = (1443791813788263050881 : Int) * 56112440608087348932225 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP0 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 0 q11EdgeS000G024082E0LogP0 q11EdgeS000G024082E0LogP1 q11EdgeS000G024082E0LogP0_exact hBridge19
theorem q11EdgeS000G024082E0LogP2_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082E0LogP2 := by
  have hBridge1 : q11EdgeS000G024082E0LogP2 = N3.frac (2084534801562002448326139111890221994876161) (3148605990996130133207302689421560847643450625) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP1 = N3.frac (1443791813788263050881) (56112440608087348932225) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443791813788263050881 : Int) * (1443791813788263050881 : Int) * (3148605990996130133207302689421560847643450625 : Int) = (2084534801562002448326139111890221994876161 : Int) * 56112440608087348932225 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP1 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (2084534801562002448326139111890221994876161) (3148605990996130133207302689421560847643450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2084534801562002448326139111890221994876161 : Int) * 3148605990996130133207302689421560847643450625 = (2084534801562002448326139111890221994876161 : Int) * 3148605990996130133207302689421560847643450625 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP1 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 1 q11EdgeS000G024082E0LogP1 q11EdgeS000G024082E0LogP2 q11EdgeS000G024082E0LogP1_exact hBridge19
theorem q11EdgeS000G024082E0LogP3_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082E0LogP3 := by
  have hBridge1 : q11EdgeS000G024082E0LogP3 = N3.frac (3009634282051960509126119177847347438992935413103345619636947841) (176675966668038362228744650643288807842544604098427501319608258890625) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP2 = N3.frac (2084534801562002448326139111890221994876161) (3148605990996130133207302689421560847643450625) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (3148605990996130133207302689421560847643450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2084534801562002448326139111890221994876161 : Int) * (1443791813788263050881 : Int) * (176675966668038362228744650643288807842544604098427501319608258890625 : Int) = (3009634282051960509126119177847347438992935413103345619636947841 : Int) * 3148605990996130133207302689421560847643450625 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP2 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (3009634282051960509126119177847347438992935413103345619636947841) (176675966668038362228744650643288807842544604098427501319608258890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3009634282051960509126119177847347438992935413103345619636947841 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 = (3009634282051960509126119177847347438992935413103345619636947841 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP2 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 2 q11EdgeS000G024082E0LogP2 q11EdgeS000G024082E0LogP3 q11EdgeS000G024082E0LogP2_exact hBridge19
theorem q11EdgeS000G024082E0LogP4_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082E0LogP4 := by
  have hBridge1 : q11EdgeS000G024082E0LogP4 = N3.frac (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP3 = N3.frac (3009634282051960509126119177847347438992935413103345619636947841) (176675966668038362228744650643288807842544604098427501319608258890625) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (176675966668038362228744650643288807842544604098427501319608258890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3009634282051960509126119177847347438992935413103345619636947841 : Int) * (1443791813788263050881 : Int) * (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) = (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921 : Int) * 176675966668038362228744650643288807842544604098427501319608258890625 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP3 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 = (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP3 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 3 q11EdgeS000G024082E0LogP3 q11EdgeS000G024082E0LogP4 q11EdgeS000G024082E0LogP3_exact hBridge19
theorem q11EdgeS000G024082E0LogP5_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082E0LogP5 := by
  have hBridge1 : q11EdgeS000G024082E0LogP5 = N3.frac (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP4 = N3.frac (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921) (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4345285338923136924881929105329375942518070636630156619479866607427033621737726097921 : Int) * (1443791813788263050881 : Int) * (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) = (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401 : Int) * 9913719686536722709464297561595270840291780649791226031085293053868325840369387456812890625 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP4 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 = (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP4 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 4 q11EdgeS000G024082E0LogP4 q11EdgeS000G024082E0LogP5 q11EdgeS000G024082E0LogP4_exact hBridge19
theorem q11EdgeS000G024082E0LogP6_exact : (q11EdgeS000G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082E0LogP6 := by
  have hBridge1 : q11EdgeS000G024082E0LogP6 = N3.frac (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281) (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625) := rfl
  have hBridge2 : q11EdgeS000G024082E0LogP5 = N3.frac (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := rfl
  have hBridge3 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hInt4 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge8 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge10 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge9.trans hBridge8
  have hInt11 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6273687400911383206630557245487301611478433666563417281616736935855293185266016429681519015535742811318401 : Int) * (1443791813788263050881 : Int) * (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 : Int) = (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281 : Int) * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 * 56112440608087348932225 := rfl
  have hBridge15 : (q11EdgeS000G024082E0LogP5 * (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281) (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281 : Int) * 31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 = (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281 : Int) * 31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 := rfl
  have hBridge19 : (q11EdgeS000G024082E0LogP5 * (q11EdgeS000G024082E0LogY ^ 2)) = q11EdgeS000G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0LogY ^ 2) 5 q11EdgeS000G024082E0LogP5 q11EdgeS000G024082E0LogP6 q11EdgeS000G024082E0LogP5_exact hBridge19
def q11EdgeS000G024082E0LogPositive : QI := ⟨((241319873197 : Rat) / 137438953472), ((482639746447 : Rat) / 274877906944)⟩
theorem q11EdgeS000G024082E0LogPositive_exact : logPos q11EdgeS000G024082E0LogArgument q11EdgeS000G024082E0LogK = q11EdgeS000G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082E0LogArgument q11EdgeS000G024082E0LogK q11EdgeS000G024082E0LogDown q11EdgeS000G024082E0LogUp q11EdgeS000G024082E0LogY q11EdgeS000G024082E0LogH0 q11EdgeS000G024082E0LogP6 q11EdgeS000G024082E0LogPositive
    q11EdgeS000G024082E0LogDown_exact q11EdgeS000G024082E0LogUp_exact q11EdgeS000G024082E0LogY_exact q11EdgeS000G024082E0LogH0_exact q11EdgeS000G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0LogDown = N3.frac (99441692863) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G024082E0LogUp = N3.frac (795533542905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082E0LogY = N3.frac (-37997260609) (236880646335) := rfl
  have hBridge7 : q11EdgeS000G024082E0LogH0 = N3.frac (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516) (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625) := rfl
  have hBridge8 : q11EdgeS000G024082E0LogP6 = N3.frac (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281) (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (99441692863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99441692862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (236880646335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236880646334 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37997260609 : Int) * 1 < (0 : Int) * 236880646335 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37997260608 rfl
  have hBridge16 : q11EdgeS000G024082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082E0LogY) = N3.frac (37997260609) (236880646335) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37997260609) (236880646335))
  have hInt18 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37997260609 : Int) * (561129161730142588507454974486474772420799134549503716343807216184323619270623288180981239852970173588574962869516 : Int) * (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) = (-21321370993569937266247615004896027873377070527519148521529655436610547141819967578877253728033244528549051609085497913695244 : Int) * 236880646335 * 556283007116018183074777180858376472053311813177482983815980248530450303376275550119658131958042414297709462890625 := rfl
  have hBridge22 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0) = N3.frac (-21321370993569937266247615004896027873377070527519148521529655436610547141819967578877253728033244528549051609085497913695244) (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21321370993569937266247615004896027873377070527519148521529655436610547141819967578877253728033244528549051609085497913695244 : Int) * (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) = (-42642741987139874532495230009792055746754141055038297043059310873221094283639935157754507456066489057098103218170995827390488 : Int) * 1 * 131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) = N3.frac (-42642741987139874532495230009792055746754141055038297043059310873221094283639935157754507456066489057098103218170995827390488) (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7394086583239977894910863918203845456548731526310348398593117200379906530302186202176708771434373613770259223568832013520168793358672730941162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37997260609 : Int) * (9057898511702419783154984173042709144683209391656051567441422576834867066811059753648185820464550462223731365203419710154561281 : Int) * (7394086583239977894910863918203845456548731526310348398593117200379906530302186202176708771434373613770259223568832013520168793358672730941162109375 : Int) = (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 236880646335 * 31214397198085802389918001648734590601473805820407225032460848720015404758297668641730189204460208329033725420279941307346774355712890625 := rfl
  have hBridge32 : ((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) = N3.frac (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129) (7394086583239977894910863918203845456548731526310348398593117200379906530302186202176708771434373613770259223568832013520168793358672730941162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (236880646335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37997260609 : Int) * (-37997260609 : Int) * (56112440608087348932225 : Int) = (1443791813788263050881 : Int) * 236880646335 * 236880646335 := rfl
  have hBridge37 : (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) = N3.frac (1443791813788263050881) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082E0LogY ^ 2) = (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogY) := pow_two q11EdgeS000G024082E0LogY
  have hBridge39 : (q11EdgeS000G024082E0LogY ^ 2) = N3.frac (1443791813788263050881) (56112440608087348932225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56112440608087348932225 - (1443791813788263050881 : Int) * 1) * (56112440608087348932225 : Int) = (54668648794299085881344 : Int) * 1 * 56112440608087348932225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2)) = N3.frac (54668648794299085881344) (56112440608087348932225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7394086583239977894910863918203845456548731526310348398593117200379906530302186202176708771434373613770259223568832013520168793358672730941162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56112440608087348932225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7203834269071613749692888159395634212247168045193422600253535398685847616229368162362613369676230339483914698035185339555816026975659622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54668648794299085881344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 56112440608087348932225 * (7203834269071613749692888159395634212247168045193422600253535398685847616229368162362613369676230339483914698035185339555816026975659622400000000000 : Int) = (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 7394086583239977894910863918203845456548731526310348398593117200379906530302186202176708771434373613770259223568832013520168793358672730941162109375 * (54668648794299085881344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))) = N3.frac (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129) (7203834269071613749692888159395634212247168045193422600253535398685847616229368162362613369676230339483914698035185339555816026975659622400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7203834269071613749692888159395634212247168045193422600253535398685847616229368162362613369676230339483914698035185339555816026975659622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * (3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 : Int) = (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 1 * 7203834269071613749692888159395634212247168045193422600253535398685847616229368162362613369676230339483914698035185339555816026975659622400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2)))) = N3.frac (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129) (3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G024082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G024082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795533542905 : Int) * 137438953472 - (99441692863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795533542904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (99441692863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (795533542904 : Int) = (1 : Int) * 1099511627776 * (99441692863 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) / q11EdgeS000G024082E0LogDown) = N3.frac (1) (795533542904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42642741987139874532495230009792055746754141055038297043059310873221094283639935157754507456066489057098103218170995827390488 : Int) * 3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 - (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375) * (720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000 : Int) = (-233122108600921196807841535468684239614627454126204361561412866752261507200263678891519122815884820375412670159515030836101077502050491992755801613 : Int) * 131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 * 3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) = N3.frac (-233122108600921196807841535468684239614627454126204361561412866752261507200263678891519122815884820375412670159515030836101077502050491992755801613) (720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-233122108600921196807841535468684239614627454126204361561412866752261507200263678891519122815884820375412670159515030836101077502050491992755801613 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000) * (35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000 : Int) = (61761382580444817012795004442111661263950954508597809374860183324715906326614344393557069508080606571705669389517681500818340580087954645957795497301387463 : Int) * 720383426907161374969288815939563421224716804519342260025353539868584761622936816236261336967623033948391469803518533955581602697565962240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogK : Rat) * L2.lo)) = N3.frac (61761382580444817012795004442111661263950954508597809374860183324715906326614344393557069508080606571705669389517681500818340580087954645957795497301387463) (35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42642741987139874532495230009792055746754141055038297043059310873221094283639935157754507456066489057098103218170995827390488 : Int) * 3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 + (344175330319030080756457201860374171857915394001271341500014672993690770295491252022841455120250009359146530348041693024750108664217880129 : Int) * 131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375) * (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) = (-388536847438751774467049171943502264784129642305063673268173883587092730004645617955537703344580397212187777359760697828140667153584080878447749269 : Int) * 131772678270819791538365576237841408798745566882772939274793745973487001792368985017402304887459806200185262679576947412109375 * 3601917134535806874846444079697817106123584022596711300126767699342923808114684081181306684838115169741957349017592669777908013487829811200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) = N3.frac (-388536847438751774467049171943502264784129642305063673268173883587092730004645617955537703344580397212187777359760697828140667153584080878447749269) (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795533542904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-388536847438751774467049171943502264784129642305063673268173883587092730004645617955537703344580397212187777359760697828140667153584080878447749269 : Int) * 795533542904 + (1 : Int) * 1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000) * (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) = (-388536847437242549550570503048124084306173046122596529653276575747148641748375062340126188216541845504543348484709247875207460976916023278447749269 : Int) * 1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 * 795533542904 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) / q11EdgeS000G024082E0LogDown)) = N3.frac (-388536847437242549550570503048124084306173046122596529653276575747148641748375062340126188216541845504543348484709247875207460976916023278447749269) (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-388536847437242549550570503048124084306173046122596529653276575747148641748375062340126188216541845504543348484709247875207460976916023278447749269 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000) * (11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000 : Int) = (20587127529070402335639682208577117445337679707626111165857057718224480965175398360792609825786447690591268785431550591627301276131392330351066872467856659 : Int) * 1200639044845268958282148026565939035374528007532237100042255899780974602704894693727102228279371723247319116339197556592636004495943270400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) / q11EdgeS000G024082E0LogDown)) + ((q11EdgeS000G024082E0LogK : Rat) * L2.hi)) = N3.frac (20587127529070402335639682208577117445337679707626111165857057718224480965175398360792609825786447690591268785431550591627301276131392330351066872467856659) (11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930558985576 : Int) * 35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000 ≤ (61761382580444817012795004442111661263950954508597809374860183324715906326614344393557069508080606571705669389517681500818340580087954645957795497301387463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11601356285010797373235147871927975760619696825226949853330113445193100745728752839708689369537268712240335295057579880377501222794817834371944706408972288 rfl
  have hInt115 : (61761382580444817012795004442111661263950954508597809374860183324715906326614344393557069508080606571705669389517681500818340580087954645957795497301387463 : Int) * 1099511627776 < ((1930558985576 : Int)+1) * 35174972016951239012172305465798995176988125220671008790300465813895740313619961730286198094122218454511302236499928415799882944217088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23573615731940441638937157593871019416368428395444058936970352368702639567891208890577508724584949742270966941442348535422381721422270165628055293591027711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogK : Rat) * L2.lo))) = N3.frac (1930558985576) 1099511627776 := root129_rdn_cert (1930558985576 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930558985788 : Int)-1) * 11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000 < (20587127529070402335639682208577117445337679707626111165857057718224480965175398360792609825786447690591268785431550591627301276131392330351066872467856659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9802245771621354124484902985859054865183149506679631013574769518835614164632489157454737788083862021007127259588648460835601852740714485362473374930960383 rfl
  have hInt119 : (20587127529070402335639682208577117445337679707626111165857057718224480965175398360792609825786447690591268785431550591627301276131392330351066872467856659 : Int) * 1099511627776 ≤ (1930558985788 : Int) * 11724990672317079670724101821932998392329375073557002930100155271298580104539987243428732698040739484837100745499976138599960981405696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922744900695725546239198836073943527146225566877371916525385752462965939907498085973994909956877463829973485911327677764359128664981514637526625069039616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) / q11EdgeS000G024082E0LogDown)) + ((q11EdgeS000G024082E0LogK : Rat) * L2.hi))) = N3.frac (1930558985788) 1099511627776 := root129_rup_cert (1930558985788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082E0LogPositive.lo = N3.frac (241319873197) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G024082E0LogPositive.hi = N3.frac (482639746447) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930558985576 : Int) * 137438953472 = (241319873197 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogK : Rat) * L2.lo))) = q11EdgeS000G024082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930558985788 : Int) * 274877906944 = (482639746447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082E0LogY * q11EdgeS000G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082E0LogY) * q11EdgeS000G024082E0LogP6) / ((1 : Rat) - (q11EdgeS000G024082E0LogY ^ 2))))) + ((q11EdgeS000G024082E0LogUp - q11EdgeS000G024082E0LogDown) / q11EdgeS000G024082E0LogDown)) + ((q11EdgeS000G024082E0LogK : Rat) * L2.hi))) = q11EdgeS000G024082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082E0LogValue : QI := ⟨((241319873197 : Rat) / 137438953472), ((482639746447 : Rat) / 274877906944)⟩
theorem q11EdgeS000G024082E0LogValue_exact : logI q11EdgeS000G024082E0LogArgument = q11EdgeS000G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082E0LogArgument q11EdgeS000G024082E0LogK q11EdgeS000G024082E0LogPositive q11EdgeS000G024082E0LogValue q11EdgeS000G024082E0LogK_exact q11EdgeS000G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0LogArgument = N3.frac (144808945830079131888875774207354464978045841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (144808945830079131888875774207354464978045841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144808945830079131888875774207354464978045840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082E0LogPositive.lo = N3.frac (241319873197) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G024082E0LogPositive.hi = N3.frac (482639746447) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G024082E0LogValue.lo = N3.frac (241319873197) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G024082E0LogValue.hi = N3.frac (482639746447) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (241319873197 : Int) * 137438953472 = (241319873197 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G024082E0LogPositive.lo = q11EdgeS000G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482639746447 : Int) * 274877906944 = (482639746447 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G024082E0LogPositive.hi = q11EdgeS000G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082E0AtanMagnitude : Rat := ((12031734750721910103721 : Rat) / 215185311650000000000)
def q11EdgeS000G024082E0AtanReduced : Rat := ((215185311650000000000 : Rat) / 12031734750721910103721)
def q11EdgeS000G024082E0AtanRatio : Rat := ((215185311650000000000 : Rat) / 12031734750721910103721)
def q11EdgeS000G024082E0AtanDown : Rat := ((19664558535 : Rat) / 1099511627776)
def q11EdgeS000G024082E0AtanUp : Rat := ((2458069817 : Rat) / 137438953472)
def q11EdgeS000G024082E0AtanIndex : Nat := 0
theorem q11EdgeS000G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082E0AtanArgument = q11EdgeS000G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082E0AtanArgument = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (12031734750721910103721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031734750721910103721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082E0AtanMagnitude = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031734750721910103721 : Int) * 215185311650000000000 = (12031734750721910103721 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082E0AtanArgument = q11EdgeS000G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082E0AtanMagnitude = q11EdgeS000G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G024082E0AtanMagnitude = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (12031734750721910103721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11816549439071910103720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (12031734750721910103721 : Int) = (215185311650000000000 : Int) * 1 * (12031734750721910103721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082E0AtanMagnitude) = N3.frac (215185311650000000000) (12031734750721910103721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082E0AtanReduced = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hInt14 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 12031734750721910103721 = (215185311650000000000 : Int) * 12031734750721910103721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082E0AtanMagnitude) = q11EdgeS000G024082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082E0AtanIndex_exact : atIdx q11EdgeS000G024082E0AtanReduced = q11EdgeS000G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G024082E0AtanReduced = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031734750721910103721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031734750721910103720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 12031734750721910103721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10310252257521910103720 rfl
  have hBridge13 : q11EdgeS000G024082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082E0AtanIndex]
theorem q11EdgeS000G024082E0AtanRatio_exact : (q11EdgeS000G024082E0AtanReduced - (q11EdgeS000G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082E0AtanReduced * ((q11EdgeS000G024082E0AtanIndex : Rat) / 4)) = q11EdgeS000G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G024082E0AtanReduced = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 12031734750721910103721) * (12031734750721910103721 : Int) = (215185311650000000000 : Int) * 12031734750721910103721 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082E0AtanReduced - ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (12031734750721910103721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031734750721910103721 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082E0AtanReduced * ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082E0AtanReduced * ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (12031734750721910103721 : Int) = (215185311650000000000 : Int) * 12031734750721910103721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082E0AtanReduced - ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082E0AtanReduced * ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (12031734750721910103721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082E0AtanRatio = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hInt35 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031734750721910103721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 12031734750721910103721 = (215185311650000000000 : Int) * 12031734750721910103721 := rfl
  have hBridge38 : ((q11EdgeS000G024082E0AtanReduced - ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082E0AtanReduced * ((q11EdgeS000G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082E0AtanDown_exact : rdn q11EdgeS000G024082E0AtanRatio = q11EdgeS000G024082E0AtanDown := by
  have hBridge1 : q11EdgeS000G024082E0AtanRatio = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hInt2 : 0 < (12031734750721910103721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19664558535 : Int) * 12031734750721910103721 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2612721648770474191265 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((19664558535 : Int)+1) * 12031734750721910103721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9419013101951435912455 rfl
  have hBridge5 : (rdn q11EdgeS000G024082E0AtanRatio) = N3.frac (19664558535) 1099511627776 := root129_rdn_cert (19664558535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19664558535 : Int) * 1099511627776 = (19664558535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082E0AtanRatio) = q11EdgeS000G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082E0AtanUp_exact : rup q11EdgeS000G024082E0AtanRatio = q11EdgeS000G024082E0AtanUp := by
  have hBridge1 : q11EdgeS000G024082E0AtanRatio = N3.frac (215185311650000000000) (12031734750721910103721) := rfl
  have hInt2 : 0 < (12031734750721910103721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19664558536 : Int)-1) * 12031734750721910103721 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2612721648770474191264 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (19664558536 : Int) * 12031734750721910103721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9419013101951435912456 rfl
  have hBridge5 : (rup q11EdgeS000G024082E0AtanRatio) = N3.frac (19664558536) 1099511627776 := root129_rup_cert (19664558536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082E0AtanUp = N3.frac (2458069817) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19664558536 : Int) * 137438953472 = (2458069817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082E0AtanRatio) = q11EdgeS000G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082E0AtanH0 : Rat := ((198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G024082E0AtanH1 : Rat := ((164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G024082E0AtanH2 : Rat := ((136016148184432398858730678540913787800960031267709581424184005090419592877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G024082E0AtanH3 : Rat := ((16072519460029812793025086668326336944253714950311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G024082E0AtanH4 : Rat := ((13294703761999532949651911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082E0AtanP1 : Rat := ((386694862376441346225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082E0AtanP2 : Rat := ((149532916588334913000849279047690321750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082E0AtanP3 : Rat := ((57823610600874052418108846625354057561126763485458673735140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082E0AtanP4 : Rat := ((22360093143413926597384576200714563781970300016092779921056464887428135964687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082E0AtanP5 : Rat := ((8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082E0AtanP6 : Rat := ((3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082E0AtanH6_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 6 0 = q11EdgeS000G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082E0AtanH5_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 5 1 = q11EdgeS000G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-386694862376441346225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH6)) = q11EdgeS000G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 5 0 q11EdgeS000G024082E0AtanH6 q11EdgeS000G024082E0AtanH5 q11EdgeS000G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81cba93e2d320b08 : q11EdgeS000G024082E0AtanH4 = N3.frac (13294703761999532949651911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanH4_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 4 2 = q11EdgeS000G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH4 = N3.frac (13294703761999532949651911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81cba93e2d320b08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-386694862376441346225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-386694862376441346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH5) = N3.frac (-386694862376441346225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-386694862376441346225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294703761999532949651911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH5)) = N3.frac (13294703761999532949651911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294703761999532949651911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294703761999532949651911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH5)) = q11EdgeS000G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 4 1 q11EdgeS000G024082E0AtanH5 q11EdgeS000G024082E0AtanH4 q11EdgeS000G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af03c0d18dca883e : q11EdgeS000G024082E0AtanH3 = N3.frac (16072519460029812793025086668326336944253714950311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanH3_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 3 3 = q11EdgeS000G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH3 = N3.frac (16072519460029812793025086668326336944253714950311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af03c0d18dca883e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH4 = N3.frac (13294703761999532949651911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81cba93e2d320b08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-386694862376441346225 : Int) * (13294703761999532949651911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-571221515731329602206641650396610280220431775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH4) = N3.frac (-571221515731329602206641650396610280220431775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-571221515731329602206641650396610280220431775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072519460029812793025086668326336944253714950311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH4)) = N3.frac (16072519460029812793025086668326336944253714950311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072519460029812793025086668326336944253714950311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072519460029812793025086668326336944253714950311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH4)) = q11EdgeS000G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 3 2 q11EdgeS000G024082E0AtanH4 q11EdgeS000G024082E0AtanH3 q11EdgeS000G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e80da8640b42ce61 : q11EdgeS000G024082E0AtanH2 = N3.frac (136016148184432398858730678540913787800960031267709581424184005090419592877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanH2_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 2 4 = q11EdgeS000G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH2 = N3.frac (136016148184432398858730678540913787800960031267709581424184005090419592877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e80da8640b42ce61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH3 = N3.frac (16072519460029812793025086668326336944253714950311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af03c0d18dca883e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-386694862376441346225 : Int) * (16072519460029812793025086668326336944253714950311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6215160700638903836645803258187583551245758342615670235934481822425975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH3) = N3.frac (-6215160700638903836645803258187583551245758342615670235934481822425975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6215160700638903836645803258187583551245758342615670235934481822425975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136016148184432398858730678540913787800960031267709581424184005090419592877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH3)) = N3.frac (136016148184432398858730678540913787800960031267709581424184005090419592877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136016148184432398858730678540913787800960031267709581424184005090419592877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136016148184432398858730678540913787800960031267709581424184005090419592877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH3)) = q11EdgeS000G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 2 3 q11EdgeS000G024082E0AtanH3 q11EdgeS000G024082E0AtanH2 q11EdgeS000G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c00cbd704cbafa2a : q11EdgeS000G024082E0AtanH1 = N3.frac (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanH1_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 1 5 = q11EdgeS000G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH1 = N3.frac (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c00cbd704cbafa2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH2 = N3.frac (136016148184432398858730678540913787800960031267709581424184005090419592877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e80da8640b42ce61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-386694862376441346225 : Int) * (136016148184432398858730678540913787800960031267709581424184005090419592877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-10519349140630547791178527809486349750447765556008003632547457102939636327603500473346860167865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH2) = N3.frac (-10519349140630547791178527809486349750447765556008003632547457102939636327603500473346860167865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-10519349140630547791178527809486349750447765556008003632547457102939636327603500473346860167865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH2)) = N3.frac (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH2)) = q11EdgeS000G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 1 4 q11EdgeS000G024082E0AtanH2 q11EdgeS000G024082E0AtanH1 q11EdgeS000G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe007c671fe40013 : q11EdgeS000G024082E0AtanH0 = N3.frac (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanH0_exact : hsum (-q11EdgeS000G024082E0AtanDown ^ 2) 0 6 = q11EdgeS000G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge8 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (-386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E0AtanH0 = N3.frac (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe007c671fe40013
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E0AtanH1 = N3.frac (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c00cbd704cbafa2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-386694862376441346225 : Int) * (164439443718488184701043135791627053775156904924794239275024561431002099976126511850348040113612757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-21195962685993120332492732940535870504748815861496987495114826214328964499001695920108934835187460448237740731137930775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH1) = N3.frac (-21195962685993120332492732940535870504748815861496987495114826214328964499001695920108934835187460448237740731137930775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-21195962685993120332492732940535870504748815861496987495114826214328964499001695920108934835187460448237740731137930775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH1)) = N3.frac (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082E0AtanDown ^ 2)) * q11EdgeS000G024082E0AtanH1)) = q11EdgeS000G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E0AtanDown ^ 2) 0 5 q11EdgeS000G024082E0AtanH1 q11EdgeS000G024082E0AtanH0 q11EdgeS000G024082E0AtanH1_exact hBridge33
theorem q11EdgeS000G024082E0AtanP0_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3500a0464d34570 : q11EdgeS000G024082E0AtanP1 = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP1_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP1 = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3500a0464d34570
  have hBridge2 : q11EdgeS000G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP0 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386694862376441346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (386694862376441346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP0 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 0 q11EdgeS000G024082E0AtanP0 q11EdgeS000G024082E0AtanP1 q11EdgeS000G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c4ddadfaf6407b5 : q11EdgeS000G024082E0AtanP2 = N3.frac (149532916588334913000849279047690321750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP2_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP2 = N3.frac (149532916588334913000849279047690321750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c4ddadfaf6407b5
  have hBridge2 : q11EdgeS000G024082E0AtanP1 = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3500a0464d34570
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386694862376441346225 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (149532916588334913000849279047690321750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP1 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (149532916588334913000849279047690321750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149532916588334913000849279047690321750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (149532916588334913000849279047690321750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP1 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 1 q11EdgeS000G024082E0AtanP1 q11EdgeS000G024082E0AtanP2 q11EdgeS000G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0db3bb0a1fc2c34d : q11EdgeS000G024082E0AtanP3 = N3.frac (57823610600874052418108846625354057561126763485458673735140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP3_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP3 = N3.frac (57823610600874052418108846625354057561126763485458673735140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db3bb0a1fc2c34d
  have hBridge2 : q11EdgeS000G024082E0AtanP2 = N3.frac (149532916588334913000849279047690321750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c4ddadfaf6407b5
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149532916588334913000849279047690321750625 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (57823610600874052418108846625354057561126763485458673735140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP2 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (57823610600874052418108846625354057561126763485458673735140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57823610600874052418108846625354057561126763485458673735140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (57823610600874052418108846625354057561126763485458673735140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP2 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 2 q11EdgeS000G024082E0AtanP2 q11EdgeS000G024082E0AtanP3 q11EdgeS000G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_35a2f2dbaaf290c8 : q11EdgeS000G024082E0AtanP4 = N3.frac (22360093143413926597384576200714563781970300016092779921056464887428135964687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP4_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP4 = N3.frac (22360093143413926597384576200714563781970300016092779921056464887428135964687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35a2f2dbaaf290c8
  have hBridge2 : q11EdgeS000G024082E0AtanP3 = N3.frac (57823610600874052418108846625354057561126763485458673735140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0db3bb0a1fc2c34d
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57823610600874052418108846625354057561126763485458673735140625 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22360093143413926597384576200714563781970300016092779921056464887428135964687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP3 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (22360093143413926597384576200714563781970300016092779921056464887428135964687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22360093143413926597384576200714563781970300016092779921056464887428135964687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22360093143413926597384576200714563781970300016092779921056464887428135964687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP3 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 3 q11EdgeS000G024082E0AtanP3 q11EdgeS000G024082E0AtanP4 q11EdgeS000G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46c2ebc5eedea025 : q11EdgeS000G024082E0AtanP5 = N3.frac (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP5_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP5 = N3.frac (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46c2ebc5eedea025
  have hBridge2 : q11EdgeS000G024082E0AtanP4 = N3.frac (22360093143413926597384576200714563781970300016092779921056464887428135964687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35a2f2dbaaf290c8
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22360093143413926597384576200714563781970300016092779921056464887428135964687890625 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP4 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP4 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 4 q11EdgeS000G024082E0AtanP4 q11EdgeS000G024082E0AtanP5 q11EdgeS000G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_82a66fa57e74c653 : q11EdgeS000G024082E0AtanP6 = N3.frac (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanP6_exact : (q11EdgeS000G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G024082E0AtanP6 = N3.frac (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82a66fa57e74c653
  have hBridge2 : q11EdgeS000G024082E0AtanP5 = N3.frac (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46c2ebc5eedea025
  have hBridge3 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19664558535 : Int) * (19664558535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (386694862376441346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E0AtanDown ^ 2) = (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanDown) := pow_two q11EdgeS000G024082E0AtanDown
  have hBridge10 : (q11EdgeS000G024082E0AtanDown ^ 2) = N3.frac (386694862376441346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8646533140816858119076888775596585972107289449870122431794405821837013438245111318794917358830556640625 : Int) * (386694862376441346225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E0AtanP5 * (q11EdgeS000G024082E0AtanDown ^ 2)) = N3.frac (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E0AtanP5 * (q11EdgeS000G024082E0AtanDown ^ 2)) = q11EdgeS000G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E0AtanDown ^ 2) 5 q11EdgeS000G024082E0AtanP5 q11EdgeS000G024082E0AtanP6 q11EdgeS000G024082E0AtanP5_exact hBridge19
def q11EdgeS000G024082E0AtanSeries : QI := ⟨((61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Rat) / (1001 * 2 ^ 520)), ((61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082E0AtanShifted : QI := ⟨((61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Rat) / (1001 * 2 ^ 520)), ((61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G024082E0AtanPositive : QI := ⟨((508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Rat) / (95462799072265625 * 2 ^ 520)), ((508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G024082E0AtanValue : QI := ⟨((853723181959 : Rat) / 549755813888), ((106715397745 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_87040ed9ab168b0c : q11EdgeS000G024082E0AtanSeries.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1c915237180f286 : q11EdgeS000G024082E0AtanSeries.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanSeries_exact : atser q11EdgeS000G024082E0AtanRatio = q11EdgeS000G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082E0AtanRatio q11EdgeS000G024082E0AtanDown q11EdgeS000G024082E0AtanUp q11EdgeS000G024082E0AtanH0 q11EdgeS000G024082E0AtanP6 q11EdgeS000G024082E0AtanSeries
    q11EdgeS000G024082E0AtanDown_exact q11EdgeS000G024082E0AtanUp_exact q11EdgeS000G024082E0AtanH0_exact q11EdgeS000G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0AtanDown = N3.frac (19664558535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082E0AtanUp = N3.frac (2458069817) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G024082E0AtanH0 = N3.frac (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe007c671fe40013
  have hBridge7 : q11EdgeS000G024082E0AtanP6 = N3.frac (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82a66fa57e74c653
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19664558535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19664558535 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (19664558535 : Int) * (198812044650005968283173283511291378452882597231988713500465655627415537930797770290562583267735425560116306501170419059177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (3909551089483075951403814489155939645027547572751271031089251634842464996408685533126251876749194852820042270600266751599665745425695 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) = N3.frac (3909551089483075951403814489155939645027547572751271031089251634842464996408685533126251876749194852820042270600266751599665745425695) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19664558535 : Int) * (3343569942921514093338192638988796145125334893865601252330690711277517367990641684822444180746530416775464102212988525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) = N3.frac (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat)) = N3.frac (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3909551089483075951403814489155939645027547572751271031089251634842464996408685533126251876749194852820042270600266751599665745425695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) - ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat))) = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3909551089483075951403814489155939645027547572751271031089251634842464996408685533126251876749194852820042270600266751599665745425695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (65749826858446722799276342700501305004999502931898128249426172668897524912331108743401974674060267378839059789758535894827279052734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (61442644317321722530283835659064029479398942373582394876128805621771279384057978797911125876324736949764474030148471481956655642582997438755118498166713247035 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) + ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat))) = N3.frac (61442644317321722530283835659064029479398942373582394876128805621771279384057978797911125876324736949764474030148471481956655642582997438755118498166713247035) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2458069817 : Int) * 1099511627776 - (19664558535 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082E0AtanUp - q11EdgeS000G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((61442644317321722530283835659064029479398942373582394876128805621771279384057978797911125876324736949764474030148471481956655642582997438755118498166713247035 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) + ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G024082E0AtanUp - q11EdgeS000G024082E0AtanDown)) = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082E0AtanSeries.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87040ed9ab168b0c
  have hBridge52 : q11EdgeS000G024082E0AtanSeries.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c915237180f286
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) - ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat))) = q11EdgeS000G024082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanH0) + ((q11EdgeS000G024082E0AtanDown * q11EdgeS000G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G024082E0AtanUp - q11EdgeS000G024082E0AtanDown)) = q11EdgeS000G024082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbc801991b15307d : q11EdgeS000G024082E0AtanShifted.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_144fdbb494ac8bc0 : q11EdgeS000G024082E0AtanShifted.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanShifted_exact : atanS q11EdgeS000G024082E0AtanReduced = q11EdgeS000G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082E0AtanReduced q11EdgeS000G024082E0AtanRatio q11EdgeS000G024082E0AtanIndex q11EdgeS000G024082E0AtanSeries q11EdgeS000G024082E0AtanShifted
    q11EdgeS000G024082E0AtanIndex_exact q11EdgeS000G024082E0AtanRatio_exact q11EdgeS000G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0AtanSeries.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87040ed9ab168b0c
  have hBridge5 : q11EdgeS000G024082E0AtanSeries.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c915237180f286
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082E0AtanSeries.lo) = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082E0AtanSeries.hi) = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082E0AtanShifted.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbc801991b15307d
  have hBridge17 : q11EdgeS000G024082E0AtanShifted.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144fdbb494ac8bc0
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082E0AtanSeries.lo) = q11EdgeS000G024082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082E0AtanSeries.hi) = q11EdgeS000G024082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9a9275dc35a1ea21 : q11EdgeS000G024082E0AtanPositive.lo = N3.frac (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db6c76cf63072a90 : q11EdgeS000G024082E0AtanPositive.hi = N3.frac (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E0AtanPositive_exact : atanP q11EdgeS000G024082E0AtanMagnitude = q11EdgeS000G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082E0AtanMagnitude q11EdgeS000G024082E0AtanReduced q11EdgeS000G024082E0AtanShifted q11EdgeS000G024082E0AtanPositive
    q11EdgeS000G024082E0AtanReduced_exact q11EdgeS000G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0AtanMagnitude = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (12031734750721910103721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11816549439071910103720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082E0AtanShifted.lo = N3.frac (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbc801991b15307d
  have hBridge24 : q11EdgeS000G024082E0AtanShifted.hi = N3.frac (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144fdbb494ac8bc0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (61442644320446592829150143882677008306421901845636741616936441743781295500642975908469711262065163358931029493279458240009183672101340862410086071758309713211 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082E0AtanShifted.hi) = N3.frac (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (61442644317321722530273710185727828684087853816806517675158035698319767072307567167320115657488237959017990126048666200780314427375374624227315097192592153285 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082E0AtanShifted.lo) = N3.frac (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082E0AtanPositive.lo = N3.frac (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a9275dc35a1ea21
  have hBridge46 : q11EdgeS000G024082E0AtanPositive.hi = N3.frac (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6c76cf63072a90
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082E0AtanShifted.hi) = q11EdgeS000G024082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082E0AtanShifted.lo) = q11EdgeS000G024082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082E0AtanValue_exact : atanI q11EdgeS000G024082E0AtanArgument = q11EdgeS000G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082E0AtanArgument q11EdgeS000G024082E0AtanMagnitude q11EdgeS000G024082E0AtanPositive q11EdgeS000G024082E0AtanValue
    q11EdgeS000G024082E0AtanMagnitude_exact q11EdgeS000G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0AtanArgument = N3.frac (12031734750721910103721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (12031734750721910103721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031734750721910103721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082E0AtanPositive.lo = N3.frac (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a9275dc35a1ea21
  have hBridge10 : q11EdgeS000G024082E0AtanPositive.hi = N3.frac (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6c76cf63072a90
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1707446363918 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101144664457737436612264502518061832404775122344630529503025043752970026054903980702911725812334326078474328166748240111901904627413317555212609224111978488901416527748661248 rfl
  have hInt13 : (508837550117072727650794133174907716433087208726588746920427221788322668612024187056172856003148054427195739889733362075895927923106045358292343510168621274328217891969781173 : Int) * 1099511627776 < ((1707446363918 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226521735392666364576055786134380842732110746464280255924252422193452966965203942240903610429488680052329428914420522996120742752829810289425576387584559111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G024082E0AtanPositive.lo) = N3.frac (1707446363918) 1099511627776 := root129_rdn_cert (1707446363918 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1707446363920 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101144666260164252780258342709813450333224479824569859996421761027112519924543661126445545660176727417007969621052889337318501071376505181816526819590987967319828135344603135 rfl
  have hInt17 : (508837550117370738507046382877497326574276426749748862207063113500899549087578181573285723112544946943365263593116434172058681339547309232863253844711373393494302801961857611 : Int) * 1099511627776 ≤ (1707446363920 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226521733590239548408061945942629224803661388984340925430855704919310473095564261817369790581646278713795787460115873770704146308866622662821658792105549632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G024082E0AtanPositive.hi) = N3.frac (1707446363920) 1099511627776 := root129_rup_cert (1707446363920 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082E0AtanValue.lo = N3.frac (853723181959) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G024082E0AtanValue.hi = N3.frac (106715397745) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707446363918 : Int) * 549755813888 = (853723181959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082E0AtanPositive.lo) = q11EdgeS000G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707446363920 : Int) * 68719476736 = (106715397745 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082E0AtanPositive.hi) = q11EdgeS000G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082E0 : EV := ⟨⟨((-3897461141 : Rat) / 17179869184), ((-3897461137 : Rat) / 17179869184)⟩, ⟨((241319873197 : Rat) / 274877906944), ((482639746447 : Rat) / 549755813888)⟩, ⟨((853723181959 : Rat) / 549755813888), ((106715397745 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G024082E0AtU_exact : edge q11EdgeS000G024082E0U q11EdgeS000G024082Y = q11EdgeS000G024082E0 := by
  refine q11Edge082_exact q11EdgeS000G024082E0U q11EdgeS000G024082Y q11EdgeS000G024082E0LogArgument q11EdgeS000G024082E0AtanArgument q11EdgeS000G024082E0LogValue q11EdgeS000G024082E0AtanValue q11EdgeS000G024082E0
    q11EdgeS000G024082E0LogArgument_exact q11EdgeS000G024082E0AtanArgument_exact q11EdgeS000G024082E0LogValue_exact q11EdgeS000G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E0U = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (12031734750721910103721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031734750721910103721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082E0LogValue.lo = N3.frac (241319873197) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G024082E0LogValue.hi = N3.frac (482639746447) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (241319873197 : Int) * (274877906944 : Int) = (241319873197 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) = N3.frac (241319873197) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482639746447 : Int) * (549755813888 : Int) = (482639746447 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) = N3.frac (482639746447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082E0AtanValue.lo = N3.frac (853723181959) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G024082E0AtanValue.hi = N3.frac (106715397745) (68719476736) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((241319873197 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33558033747 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-33558033747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031734750721910103721 : Int) * (-33558033747 : Int) * (1374874961926256708971009146880000 : Int) = (-403761360799678491872969588272587 : Int) * 5001765973888747645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-403761360799678491872969588272587) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (853723181959 : Int) * (4296484256019552215534403584 : Int) = (287044826519807925816171875 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.lo) = N3.frac (287044826519807925816171875) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374874961926256708971009146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-403761360799678491872969588272587 : Int) * 4296484256019552215534403584 + (287044826519807925816171875 : Int) * 1374874961926256708971009146880000) * (1374874961926256708971009146880000 : Int) = (-311907016313339955611794588272587 : Int) * 1374874961926256708971009146880000 * 4296484256019552215534403584 := rfl
  have hBridge57 : ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.lo)) = N3.frac (-311907016313339955611794588272587) (1374874961926256708971009146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482639746447 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67116067441 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67116067441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031734750721910103721 : Int) * (-67116067441 : Int) * (2749749923852513417942018293760000 : Int) = (-807522720961675041957677941047961 : Int) * 5001765973888747645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-807522720961675041957677941047961) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (106715397745 : Int) * (537060532002444026941800448 : Int) = (35880603315018019108203125 : Int) * 1000353194777749529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.hi) = N3.frac (35880603315018019108203125) (537060532002444026941800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537060532002444026941800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749749923852513417942018293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-807522720961675041957677941047961 : Int) * 537060532002444026941800448 + (35880603315018019108203125 : Int) * 2749749923852513417942018293760000) * (2749749923852513417942018293760000 : Int) = (-623814031988782784123677941047961 : Int) * 2749749923852513417942018293760000 * 537060532002444026941800448 := rfl
  have hBridge77 : ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.hi)) = N3.frac (-623814031988782784123677941047961) (2749749923852513417942018293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374874961926256708971009146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-249437513024 : Int) * 1374874961926256708971009146880000 ≤ (-311907016313339955611794588272587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416360913539618017163276596543488 rfl
  have hInt80 : (-311907016313339955611794588272587 : Int) * 1099511627776 < ((-249437513024 : Int)+1) * 1374874961926256708971009146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958514048386638691807732550336511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.lo))) = N3.frac (-249437513024) 1099511627776 := root129_rdn_cert (-249437513024 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749749923852513417942018293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-249437512768 : Int)-1) * 2749749923852513417942018293760000 < (-623814031988782784123677941047961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021799815945679185763826625675263 rfl
  have hInt84 : (-623814031988782784123677941047961 : Int) * 1099511627776 ≤ (-249437512768 : Int) * 2749749923852513417942018293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1727950107906834232178191668084736 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.hi))) = N3.frac (-249437512768) 1099511627776 := root129_rup_cert (-249437512768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082E0.g.lo = N3.frac (-3897461141) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-249437513024 : Int) * 17179869184 = (-3897461141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.lo))) = q11EdgeS000G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082E0.g.hi = N3.frac (-3897461137) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-249437512768 : Int) * 17179869184 = (-3897461137 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E0AtanValue.hi))) = q11EdgeS000G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082E0.l.lo = N3.frac (241319873197) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (241319873197 : Int) * 274877906944 = (241319873197 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.lo) = q11EdgeS000G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082E0.l.hi = N3.frac (482639746447) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482639746447 : Int) * 549755813888 = (482639746447 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E0LogValue.hi) = q11EdgeS000G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082E0.a.lo = N3.frac (853723181959) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853723181959 : Int) * 549755813888 = (853723181959 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G024082E0AtanValue.lo = q11EdgeS000G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082E0.a.hi = N3.frac (106715397745) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106715397745 : Int) * 68719476736 = (106715397745 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G024082E0AtanValue.hi = q11EdgeS000G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082E0_exact : edge (q11EdgeS000G024082X) q11EdgeS000G024082Y = q11EdgeS000G024082E0 := by
  rw [q11EdgeS000G024082E0U_exact]
  exact q11EdgeS000G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
