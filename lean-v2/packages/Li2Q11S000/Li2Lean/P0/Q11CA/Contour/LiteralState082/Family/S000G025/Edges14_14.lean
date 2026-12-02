/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082E0U : Rat := ((12031712650201017808249 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082E0LogArgument : Rat := ((144812272115943368346412443458933231732446001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082E0AtanArgument : Rat := ((12031712650201017808249 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082E0U_exact : q11EdgeS000G025082X = q11EdgeS000G025082E0U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082E0U = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031712650201017808249 : Int) * 5001913114507205005000 = (12031712650201017808249 : Int) * 5001913114507205005000 := rfl
  have hBridge6 : q11EdgeS000G025082X = q11EdgeS000G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G025082E0LogArgument_exact : q11EdgeS000G025082E0U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082E0LogArgument := by
  have hBridge1 : q11EdgeS000G025082E0U = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031712650201017808249 : Int) * (12031712650201017808249 : Int) * (25019134805079167728249128057097050025000000 : Int) = (144762109297007199512809943458933231732446001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082E0U * q11EdgeS000G025082E0U) = N3.frac (144762109297007199512809943458933231732446001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0U ^ 2) = (q11EdgeS000G025082E0U * q11EdgeS000G025082E0U) := pow_two q11EdgeS000G025082E0U
  have hBridge8 : (q11EdgeS000G025082E0U ^ 2) = N3.frac (144762109297007199512809943458933231732446001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144762109297007199512809943458933231732446001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082E0U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082E0LogArgument = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 = (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082E0U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082E0AtanArgument_exact : q11EdgeS000G025082E0U / q11EdgeS000G025082Y = q11EdgeS000G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G025082E0U = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031712650201017808249 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (12031712650201017808249 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082E0U / q11EdgeS000G025082Y) = N3.frac (12031712650201017808249) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082E0AtanArgument = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031712650201017808249 : Int) * 223970576050000000000 = (12031712650201017808249 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082E0U / q11EdgeS000G025082Y) = q11EdgeS000G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082E0LogK : Int := 3
def q11EdgeS000G025082E0LogDown : Rat := ((795505011847 : Rat) / 1099511627776)
def q11EdgeS000G025082E0LogUp : Rat := ((99438126481 : Rat) / 137438953472)
def q11EdgeS000G025082E0LogY : Rat := ((-304006615929 : Rat) / 1895016639623)
theorem q11EdgeS000G025082E0LogK_exact : logRed q11EdgeS000G025082E0LogArgument = q11EdgeS000G025082E0LogK := by
  have hBridge1 : q11EdgeS000G025082E0LogArgument = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1326040614630805909284104564396663758554001 : Int) * 144812272115943368346412443458933231732446001 + (-7675203631890796389332357143023301310143543 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082E0LogArgument.num = (144812272115943368346412443458933231732446001 : Int) ∧ q11EdgeS000G025082E0LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (1326040614630805909284104564396663758554001) (-7675203631890796389332357143023301310143543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144812272115943368346412443458933231732446001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144812272115943368346412443458933231732446001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144812272115943368346412443458933231732446001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144812272115943368346412443458933231732446001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082E0LogArgument / pow2z (2 : Int)) = N3.frac (144812272115943368346412443458933231732446001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100076539220316670912996512228388200100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100076539220316670912996512228388200099999999 rfl
  have hInt41 : (4 : Int) * 100076539220316670912996512228388200100000000 < (144812272115943368346412443458933231732446001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34130659466563421387251281463246894797338002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144812272115943368346412443458933231732446001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G025082E0LogDown_exact : rdn (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK) = q11EdgeS000G025082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogArgument = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200153078440633341825993024456776400200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144812272115943368346412443458933231732446001 : Int) * 1 * (200153078440633341825993024456776400200000000 : Int) = (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK) = N3.frac (144812272115943368346412443458933231732446001) (200153078440633341825993024456776400200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200153078440633341825993024456776400200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795505011847 : Int) * 200153078440633341825993024456776400200000000 ≤ (144812272115943368346412443458933231732446001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12401856926517624365970450110905904131723776 rfl
  have hInt18 : (144812272115943368346412443458933231732446001 : Int) * 1099511627776 < ((795505011847 : Int)+1) * 200153078440633341825993024456776400200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187751221514115717460022574345870496068276223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK)) = N3.frac (795505011847) 1099511627776 := root129_rdn_cert (795505011847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082E0LogDown = N3.frac (795505011847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795505011847 : Int) * 1099511627776 = (795505011847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK)) = q11EdgeS000G025082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082E0LogUp_exact : rup (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK) = q11EdgeS000G025082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogArgument = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200153078440633341825993024456776400200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144812272115943368346412443458933231732446001 : Int) * 1 * (200153078440633341825993024456776400200000000 : Int) = (144812272115943368346412443458933231732446001 : Int) * 25019134805079167728249128057097050025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK) = N3.frac (144812272115943368346412443458933231732446001) (200153078440633341825993024456776400200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200153078440633341825993024456776400200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795505011848 : Int)-1) * 200153078440633341825993024456776400200000000 < (144812272115943368346412443458933231732446001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12401856926517624365970450110905904131723775 rfl
  have hInt18 : (144812272115943368346412443458933231732446001 : Int) * 1099511627776 ≤ (795505011848 : Int) * 200153078440633341825993024456776400200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187751221514115717460022574345870496068276224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK)) = N3.frac (795505011848) 1099511627776 := root129_rup_cert (795505011848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082E0LogUp = N3.frac (99438126481) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795505011848 : Int) * 137438953472 = (99438126481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082E0LogArgument / pow2z q11EdgeS000G025082E0LogK)) = q11EdgeS000G025082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082E0LogY_exact : logCoordinate q11EdgeS000G025082E0LogDown = q11EdgeS000G025082E0LogY := by
  have hBridge1 : q11EdgeS000G025082E0LogDown = N3.frac (795505011847) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795505011847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304006615929 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082E0LogDown - (1 : Rat)) = N3.frac (-304006615929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795505011847 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895016639623 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082E0LogDown + (1 : Rat)) = N3.frac (1895016639623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304006615929 : Int) * 1099511627776 * (1895016639623 : Int) = (-304006615929 : Int) * 1099511627776 * (1895016639623 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082E0LogDown - (1 : Rat)) / (q11EdgeS000G025082E0LogDown + (1 : Rat))) = N3.frac (-304006615929) (1895016639623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082E0LogDown = ((q11EdgeS000G025082E0LogDown - (1 : Rat)) / (q11EdgeS000G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082E0LogDown = N3.frac (-304006615929) (1895016639623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt23 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304006615929 : Int) * 1895016639623 = (-304006615929 : Int) * 1895016639623 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082E0LogDown = q11EdgeS000G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082E0LogH0 : Rat := ((231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828 : Rat) / 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865)
def q11EdgeS000G025082E0LogH1 : Rat := ((65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729 : Rat) / 192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555)
def q11EdgeS000G025082E0LogH2 : Rat := ((3632788788684941101813911682737121420692854974873054510808254165161726597728 : Rat) / 17829488985754625517325275476165098618995323351217721304688178655953268085265)
def q11EdgeS000G025082E0LogH3 : Rat := ((144754328561896439636231700168869228687259780971735 : Rat) / 992985338469834013046746846414890716488132209293357)
def q11EdgeS000G025082E0LogH4 : Rat := ((40333748911685940238200788 : Rat) / 355517718380356658304630771)
def q11EdgeS000G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082E0LogP1 : Rat := ((92420022528602516533041 : Rat) / 3591088064448047053582129)
def q11EdgeS000G025082E0LogP2 : Rat := ((8541460564187396693898646378867883746444707681 : Rat) / 12895913486621220948659049953440139175170548172641)
def q11EdgeS000G025082E0LogP3 : Rat := ((789401977769369163670026232585110596916143250065883137149758822987921 : Rat) / 46310361001960066278766949288740515893494346366799276116073191314164332689)
def q11EdgeS000G025082E0LogP4 : Rat := ((72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761 : Rat) / 166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881)
def q11EdgeS000G025082E0LogP5 : Rat := ((6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201 : Rat) / 597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649)
def q11EdgeS000G025082E0LogP6 : Rat := ((623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241 : Rat) / 2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721)
theorem q11EdgeS000G025082E0LogH6_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 6 0 = q11EdgeS000G025082E0LogH6 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082E0LogH5_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 5 1 = q11EdgeS000G025082E0LogH5 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3591088064448047053582129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH6)) = q11EdgeS000G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 5 0 q11EdgeS000G025082E0LogH6 q11EdgeS000G025082E0LogH5 q11EdgeS000G025082E0LogH6_exact hBridge32
theorem q11EdgeS000G025082E0LogH4_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 4 2 = q11EdgeS000G025082E0LogH4 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH4 = N3.frac (40333748911685940238200788) (355517718380356658304630771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39501968708928517589403419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (1 : Int) * (39501968708928517589403419 : Int) = (92420022528602516533041 : Int) * 3591088064448047053582129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH5) = N3.frac (92420022528602516533041) (39501968708928517589403419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39501968708928517589403419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355517718380356658304630771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39501968708928517589403419 + (92420022528602516533041 : Int) * 9) * (355517718380356658304630771 : Int) = (40333748911685940238200788 : Int) * 9 * 39501968708928517589403419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH5)) = N3.frac (40333748911685940238200788) (355517718380356658304630771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355517718380356658304630771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355517718380356658304630771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40333748911685940238200788 : Int) * 355517718380356658304630771 = (40333748911685940238200788 : Int) * 355517718380356658304630771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH5)) = q11EdgeS000G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 4 1 q11EdgeS000G025082E0LogH5 q11EdgeS000G025082E0LogH4 q11EdgeS000G025082E0LogH5_exact hBridge32
theorem q11EdgeS000G025082E0LogH3_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 3 3 = q11EdgeS000G025082E0LogH3 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH3 = N3.frac (144754328561896439636231700168869228687259780971735) (992985338469834013046746846414890716488132209293357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH4 = N3.frac (40333748911685940238200788) (355517718380356658304630771) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355517718380356658304630771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141855048352833430435249549487841530926876029899051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (40333748911685940238200788 : Int) * (141855048352833430435249549487841530926876029899051 : Int) = (414182887009001314426021525861099680054821581812 : Int) * 3591088064448047053582129 * 355517718380356658304630771 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH4) = N3.frac (414182887009001314426021525861099680054821581812) (141855048352833430435249549487841530926876029899051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141855048352833430435249549487841530926876029899051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (992985338469834013046746846414890716488132209293357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141855048352833430435249549487841530926876029899051 + (414182887009001314426021525861099680054821581812 : Int) * 7) * (992985338469834013046746846414890716488132209293357 : Int) = (144754328561896439636231700168869228687259780971735 : Int) * 7 * 141855048352833430435249549487841530926876029899051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH4)) = N3.frac (144754328561896439636231700168869228687259780971735) (992985338469834013046746846414890716488132209293357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (992985338469834013046746846414890716488132209293357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (992985338469834013046746846414890716488132209293357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144754328561896439636231700168869228687259780971735 : Int) * 992985338469834013046746846414890716488132209293357 = (144754328561896439636231700168869228687259780971735 : Int) * 992985338469834013046746846414890716488132209293357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH4)) = q11EdgeS000G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 3 2 q11EdgeS000G025082E0LogH4 q11EdgeS000G025082E0LogH3 q11EdgeS000G025082E0LogH4_exact hBridge32
theorem q11EdgeS000G025082E0LogH2_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 2 4 = q11EdgeS000G025082E0LogH2 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH2 = N3.frac (3632788788684941101813911682737121420692854974873054510808254165161726597728) (17829488985754625517325275476165098618995323351217721304688178655953268085265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH3 = N3.frac (144754328561896439636231700168869228687259780971735) (992985338469834013046746846414890716488132209293357) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (992985338469834013046746846414890716488132209293357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3565897797150925103465055095233019723799064670243544260937635731190653617053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (144754328561896439636231700168869228687259780971735 : Int) * (3565897797150925103465055095233019723799064670243544260937635731190653617053 : Int) = (13378198306803199669771317500820339378758060925902049974123686794214596135 : Int) * 3591088064448047053582129 * 992985338469834013046746846414890716488132209293357 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH3) = N3.frac (13378198306803199669771317500820339378758060925902049974123686794214596135) (3565897797150925103465055095233019723799064670243544260937635731190653617053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3565897797150925103465055095233019723799064670243544260937635731190653617053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17829488985754625517325275476165098618995323351217721304688178655953268085265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3565897797150925103465055095233019723799064670243544260937635731190653617053 + (13378198306803199669771317500820339378758060925902049974123686794214596135 : Int) * 5) * (17829488985754625517325275476165098618995323351217721304688178655953268085265 : Int) = (3632788788684941101813911682737121420692854974873054510808254165161726597728 : Int) * 5 * 3565897797150925103465055095233019723799064670243544260937635731190653617053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH3)) = N3.frac (3632788788684941101813911682737121420692854974873054510808254165161726597728) (17829488985754625517325275476165098618995323351217721304688178655953268085265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17829488985754625517325275476165098618995323351217721304688178655953268085265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17829488985754625517325275476165098618995323351217721304688178655953268085265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3632788788684941101813911682737121420692854974873054510808254165161726597728 : Int) * 17829488985754625517325275476165098618995323351217721304688178655953268085265 = (3632788788684941101813911682737121420692854974873054510808254165161726597728 : Int) * 17829488985754625517325275476165098618995323351217721304688178655953268085265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH3)) = q11EdgeS000G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 2 3 q11EdgeS000G025082E0LogH3 q11EdgeS000G025082E0LogH2 q11EdgeS000G025082E0LogH3_exact hBridge32
theorem q11EdgeS000G025082E0LogH1_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 1 5 = q11EdgeS000G025082E0LogH1 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH1 = N3.frac (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729) (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH2 = N3.frac (3632788788684941101813911682737121420692854974873054510808254165161726597728) (17829488985754625517325275476165098618995323351217721304688178655953268085265) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17829488985754625517325275476165098618995323351217721304688178655953268085265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (3632788788684941101813911682737121420692854974873054510808254165161726597728 : Int) * (64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185 : Int) = (335742421691916903430223524064677351065730358874192687244651591405538600487717744931112591027530848 : Int) * 3591088064448047053582129 * 17829488985754625517325275476165098618995323351217721304688178655953268085265 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH2) = N3.frac (335742421691916903430223524064677351065730358874192687244651591405538600487717744931112591027530848) (64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185 + (335742421691916903430223524064677351065730358874192687244651591405538600487717744931112591027530848 : Int) * 3) * (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 : Int) = (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729 : Int) * 3 * 64027265091951351734999003505912946661340978823738175984816538192355217978901463201093355971252229185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH2)) = N3.frac (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729) (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729 : Int) * 192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 = (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729 : Int) * 192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH2)) = q11EdgeS000G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 1 4 q11EdgeS000G025082E0LogH2 q11EdgeS000G025082E0LogH1 q11EdgeS000G025082E0LogH2_exact hBridge32
theorem q11EdgeS000G025082E0LogH0_exact : hsum (q11EdgeS000G025082E0LogY ^ 2) 0 6 = q11EdgeS000G025082E0LogH0 := by
  have hBridge1 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt2 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge6 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge8 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E0LogH0 = N3.frac (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828) (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E0LogH1 = N3.frac (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729) (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555) := rfl
  have hInt19 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92420022528602516533041 : Int) * (65034492357027102445289674078106978714538169900360754046550492966571833780364616435886693744334821729 : Int) * (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) = (2003496416257557661321090982641144824066044002654207708420363367534460847819712523818384773620893704446194890178282624415963 : Int) * 3591088064448047053582129 * 192081795275854055204997010517738839984022936471214527954449614577065653936704389603280067913756687555 := rfl
  have hBridge23 : ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH1) = N3.frac (2003496416257557661321090982641144824066044002654207708420363367534460847819712523818384773620893704446194890178282624415963) (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 + (2003496416257557661321090982641144824066044002654207708420363367534460847819712523818384773620893704446194890178282624415963 : Int) * 1) * (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) = (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828 : Int) * 1 * 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH1)) = N3.frac (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828) (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828 : Int) * 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 = (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828 : Int) * 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082E0LogY ^ 2) * q11EdgeS000G025082E0LogH1)) = q11EdgeS000G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 0 5 q11EdgeS000G025082E0LogH1 q11EdgeS000G025082E0LogH0 q11EdgeS000G025082E0LogH1_exact hBridge32
theorem q11EdgeS000G025082E0LogP0_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082E0LogP0 := by
  have hBridge1 : q11EdgeS000G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082E0LogP1_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082E0LogP1 := by
  have hBridge1 : q11EdgeS000G025082E0LogP1 = N3.frac (92420022528602516533041) (3591088064448047053582129) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92420022528602516533041 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP0 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92420022528602516533041 : Int) * 3591088064448047053582129 = (92420022528602516533041 : Int) * 3591088064448047053582129 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP0 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 0 q11EdgeS000G025082E0LogP0 q11EdgeS000G025082E0LogP1 q11EdgeS000G025082E0LogP0_exact hBridge19
theorem q11EdgeS000G025082E0LogP2_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082E0LogP2 := by
  have hBridge1 : q11EdgeS000G025082E0LogP2 = N3.frac (8541460564187396693898646378867883746444707681) (12895913486621220948659049953440139175170548172641) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP1 = N3.frac (92420022528602516533041) (3591088064448047053582129) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12895913486621220948659049953440139175170548172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92420022528602516533041 : Int) * (92420022528602516533041 : Int) * (12895913486621220948659049953440139175170548172641 : Int) = (8541460564187396693898646378867883746444707681 : Int) * 3591088064448047053582129 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP1 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (8541460564187396693898646378867883746444707681) (12895913486621220948659049953440139175170548172641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12895913486621220948659049953440139175170548172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12895913486621220948659049953440139175170548172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8541460564187396693898646378867883746444707681 : Int) * 12895913486621220948659049953440139175170548172641 = (8541460564187396693898646378867883746444707681 : Int) * 12895913486621220948659049953440139175170548172641 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP1 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 1 q11EdgeS000G025082E0LogP1 q11EdgeS000G025082E0LogP2 q11EdgeS000G025082E0LogP1_exact hBridge19
theorem q11EdgeS000G025082E0LogP3_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082E0LogP3 := by
  have hBridge1 : q11EdgeS000G025082E0LogP3 = N3.frac (789401977769369163670026232585110596916143250065883137149758822987921) (46310361001960066278766949288740515893494346366799276116073191314164332689) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP2 = N3.frac (8541460564187396693898646378867883746444707681) (12895913486621220948659049953440139175170548172641) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (12895913486621220948659049953440139175170548172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46310361001960066278766949288740515893494346366799276116073191314164332689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8541460564187396693898646378867883746444707681 : Int) * (92420022528602516533041 : Int) * (46310361001960066278766949288740515893494346366799276116073191314164332689 : Int) = (789401977769369163670026232585110596916143250065883137149758822987921 : Int) * 12895913486621220948659049953440139175170548172641 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP2 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (789401977769369163670026232585110596916143250065883137149758822987921) (46310361001960066278766949288740515893494346366799276116073191314164332689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46310361001960066278766949288740515893494346366799276116073191314164332689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46310361001960066278766949288740515893494346366799276116073191314164332689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (789401977769369163670026232585110596916143250065883137149758822987921 : Int) * 46310361001960066278766949288740515893494346366799276116073191314164332689 = (789401977769369163670026232585110596916143250065883137149758822987921 : Int) * 46310361001960066278766949288740515893494346366799276116073191314164332689 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP2 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 2 q11EdgeS000G025082E0LogP2 q11EdgeS000G025082E0LogP3 q11EdgeS000G025082E0LogP2_exact hBridge19
theorem q11EdgeS000G025082E0LogP4_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082E0LogP4 := by
  have hBridge1 : q11EdgeS000G025082E0LogP4 = N3.frac (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761) (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP3 = N3.frac (789401977769369163670026232585110596916143250065883137149758822987921) (46310361001960066278766949288740515893494346366799276116073191314164332689) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (46310361001960066278766949288740515893494346366799276116073191314164332689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (789401977769369163670026232585110596916143250065883137149758822987921 : Int) * (92420022528602516533041 : Int) * (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 : Int) = (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761 : Int) * 46310361001960066278766949288740515893494346366799276116073191314164332689 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP3 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761) (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761 : Int) * 166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 = (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761 : Int) * 166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP3 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 3 q11EdgeS000G025082E0LogP3 q11EdgeS000G025082E0LogP4 q11EdgeS000G025082E0LogP3_exact hBridge19
theorem q11EdgeS000G025082E0LogP5_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082E0LogP5 := by
  have hBridge1 : q11EdgeS000G025082E0LogP5 = N3.frac (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201) (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP4 = N3.frac (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761) (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72956548569568481037553652437047006941748190037775521676830633932941760488320270973540397761 : Int) * (92420022528602516533041 : Int) * (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 : Int) = (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201 : Int) * 166304584654419095415581827288085575743742802139579677882640358941182384360783021301541184340914881 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP4 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201) (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201 : Int) * 597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 = (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201 : Int) * 597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP4 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 4 q11EdgeS000G025082E0LogP4 q11EdgeS000G025082E0LogP5 q11EdgeS000G025082E0LogP4_exact hBridge19
theorem q11EdgeS000G025082E0LogP6_exact : (q11EdgeS000G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082E0LogP6 := by
  have hBridge1 : q11EdgeS000G025082E0LogP6 = N3.frac (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241) (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721) := rfl
  have hBridge2 : q11EdgeS000G025082E0LogP5 = N3.frac (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201) (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649) := rfl
  have hBridge3 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hInt4 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge8 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge10 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge9.trans hBridge8
  have hInt11 : (597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6742645862408602719436223101232741860541736370124926864084836845867537882016758004265257781830319986112313838921201 : Int) * (92420022528602516533041 : Int) * (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 : Int) = (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241 : Int) * 597214409015474257552185240277723182055881657210536457032044608799073409513670694648255973583233147408401911855088131761649 * 3591088064448047053582129 := rfl
  have hBridge15 : (q11EdgeS000G025082E0LogP5 * (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241) (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241 : Int) * 2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 = (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241 : Int) * 2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 := rfl
  have hBridge19 : (q11EdgeS000G025082E0LogP5 * (q11EdgeS000G025082E0LogY ^ 2)) = q11EdgeS000G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0LogY ^ 2) 5 q11EdgeS000G025082E0LogP5 q11EdgeS000G025082E0LogP6 q11EdgeS000G025082E0LogP5_exact hBridge19
def q11EdgeS000G025082E0LogPositive : QI := ⟨((1930519551925 : Rat) / 1099511627776), ((965259776069 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082E0LogPositive_exact : logPos q11EdgeS000G025082E0LogArgument q11EdgeS000G025082E0LogK = q11EdgeS000G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082E0LogArgument q11EdgeS000G025082E0LogK q11EdgeS000G025082E0LogDown q11EdgeS000G025082E0LogUp q11EdgeS000G025082E0LogY q11EdgeS000G025082E0LogH0 q11EdgeS000G025082E0LogP6 q11EdgeS000G025082E0LogPositive
    q11EdgeS000G025082E0LogDown_exact q11EdgeS000G025082E0LogUp_exact q11EdgeS000G025082E0LogY_exact q11EdgeS000G025082E0LogH0_exact q11EdgeS000G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0LogDown = N3.frac (795505011847) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082E0LogUp = N3.frac (99438126481) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G025082E0LogY = N3.frac (-304006615929) (1895016639623) := rfl
  have hBridge7 : q11EdgeS000G025082E0LogH0 = N3.frac (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828) (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865) := rfl
  have hBridge8 : q11EdgeS000G025082E0LogP6 = N3.frac (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241) (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795505011847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795505011846 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895016639623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895016639622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304006615929 : Int) * 1 < (0 : Int) * 1895016639623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304006615928 rfl
  have hBridge16 : q11EdgeS000G025082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082E0LogY) = N3.frac (304006615929) (1895016639623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304006615929) (1895016639623))
  have hInt18 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304006615929 : Int) * (231931043887215146818912408489564569915580482028710743665757537755177723510582929963396934603165655456680930954387213352650828 : Int) * (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) = (-70508571781032658332368450681179415210771943553190953800631921329175031022418338356285917926080511445982742873748560987247900701839839212 : Int) * 1895016639623 * 229927547470957589157591317506923425091514438026056535957337174387643262662763217439578549829544761752234736064208930728234865 := rfl
  have hBridge22 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0) = N3.frac (-70508571781032658332368450681179415210771943553190953800631921329175031022418338356285917926080511445982742873748560987247900701839839212) (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70508571781032658332368450681179415210771943553190953800631921329175031022418338356285917926080511445982742873748560987247900701839839212 : Int) * (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) = (-141017143562065316664736901362358830421543887106381907601263842658350062044836676712571835852161022891965485747497121974495801403679678424 : Int) * 1 * 435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) = N3.frac (-141017143562065316664736901362358830421543887106381907601263842658350062044836676712571835852161022891965485747497121974495801403679678424) (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4064146557129630172752667943536891476106582018989261457072350644752208179572020452426004137033630326891391387459832224108264215939642764846831658355565710478183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304006615929 : Int) * (623155482506191607279839477295411864891542054410230805868882902300484394875552423440318913418278071599183242492671602239081455354111902241 : Int) * (4064146557129630172752667943536891476106582018989261457072350644752208179572020452426004137033630326891391387459832224108264215939642764846831658355565710478183 : Int) = (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 1895016639623 * 2144649536131863753911089972677692368868102415212847981961569653526482985896896682716798827907845434545972702531870080551260613894909131924673970721 := rfl
  have hBridge32 : ((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) = N3.frac (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889) (4064146557129630172752667943536891476106582018989261457072350644752208179572020452426004137033630326891391387459832224108264215939642764846831658355565710478183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895016639623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304006615929 : Int) * (-304006615929 : Int) * (3591088064448047053582129 : Int) = (92420022528602516533041 : Int) * 1895016639623 * 1895016639623 := rfl
  have hBridge37 : (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) = N3.frac (92420022528602516533041) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082E0LogY ^ 2) = (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogY) := pow_two q11EdgeS000G025082E0LogY
  have hBridge39 : (q11EdgeS000G025082E0LogY ^ 2) = N3.frac (92420022528602516533041) (3591088064448047053582129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3591088064448047053582129 - (92420022528602516533041 : Int) * 1) * (3591088064448047053582129 : Int) = (3498668041919444537049088 : Int) * 1 * 3591088064448047053582129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2)) = N3.frac (3498668041919444537049088) (3591088064448047053582129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4064146557129630172752667943536891476106582018989261457072350644752208179572020452426004137033630326891391387459832224108264215939642764846831658355565710478183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3591088064448047053582129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3959551930200815468903760903783530012887261599022037754844491841057886667203611740208571696803231822554151441017211712419225358177698128772073795472123836235776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498668041919444537049088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 3591088064448047053582129 * (3959551930200815468903760903783530012887261599022037754844491841057886667203611740208571696803231822554151441017211712419225358177698128772073795472123836235776 : Int) = (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 4064146557129630172752667943536891476106582018989261457072350644752208179572020452426004137033630326891391387459832224108264215939642764846831658355565710478183 * (3498668041919444537049088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))) = N3.frac (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889) (3959551930200815468903760903783530012887261599022037754844491841057886667203611740208571696803231822554151441017211712419225358177698128772073795472123836235776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3959551930200815468903760903783530012887261599022037754844491841057886667203611740208571696803231822554151441017211712419225358177698128772073795472123836235776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * (1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 : Int) = (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 1 * 3959551930200815468903760903783530012887261599022037754844491841057886667203611740208571696803231822554151441017211712419225358177698128772073795472123836235776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2)))) = N3.frac (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889) (1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G025082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G025082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99438126481 : Int) * 1099511627776 - (795505011847 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795505011847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795505011847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795505011847 : Int) = (1 : Int) * 1099511627776 * (795505011847 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) / q11EdgeS000G025082E0LogDown) = N3.frac (1) (795505011847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-141017143562065316664736901362358830421543887106381907601263842658350062044836676712571835852161022891965485747497121974495801403679678424 : Int) * 1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 - (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895) * (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) = (-35240869549231119679449049714505456760109186103537664525845853762692891354000568403959826868157513486264375720441066008999198964187824037789991412848371744148703 : Int) * 435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 * 1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) = N3.frac (-35240869549231119679449049714505456760109186103537664525845853762692891354000568403959826868157513486264375720441066008999198964187824037789991412848371744148703) (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35240869549231119679449049714505456760109186103537664525845853762692891354000568403959826868157513486264375720441066008999198964187824037789991412848371744148703 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840) * (10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000 : Int) = (18232793009611903226056148388333698938858452065414088151485090641293662907244004839167851999643067623940264895928638678539431286215000657907205507537879265693834698557488144209 : Int) * 108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogK : Rat) * L2.lo)) = N3.frac (18232793009611903226056148388333698938858452065414088151485090641293662907244004839167851999643067623940264895928638678539431286215000657907205507537879265693834698557488144209) (10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-141017143562065316664736901362358830421543887106381907601263842658350062044836676712571835852161022891965485747497121974495801403679678424 : Int) * 1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 + (189443389434310470318805360398918390483952664575642657208025643611938189983590041344526208764825066241175662830562488379021492431583857755467281396889 : Int) * 435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895) * (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) = (-35240869528392346841674897979436867116228163150302871422525161469810070556687367505764922320259630522133618433911743097637325242495459870315767059746970790490913 : Int) * 435716528365171862791368117882731279054103251600124946084088961499249678385685495404077813539335373859582006847091536670405620118609055895 * 1979775965100407734451880451891765006443630799511018877422245920528943333601805870104285848401615911277075720508605856209612679088849064386036897736061918117888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) = N3.frac (-35240869528392346841674897979436867116228163150302871422525161469810070556687367505764922320259630522133618433911743097637325242495459870315767059746970790490913) (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795505011847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35240869528392346841674897979436867116228163150302871422525161469810070556687367505764922320259630522133618433911743097637325242495459870315767059746970790490913 : Int) * 795505011847 + (1 : Int) * 108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840) * (15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120 : Int) = (-5034409932607924022714712046409196066139726518479448262004050501560054941117296035220111778690586786278973994692798951417438039008912598674383435586869867272599 : Int) * 108887678080522425394853424854047075354399693973106038258223525629091883348099322855735721662088875120239164627973322091528697349886698541232029375483405496483840 * 795505011847 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) / q11EdgeS000G025082E0LogDown)) = N3.frac (-5034409932607924022714712046409196066139726518479448262004050501560054941117296035220111778690586786278973994692798951417438039008912598674383435586869867272599) (15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5034409932607924022714712046409196066139726518479448262004050501560054941117296035220111778690586786278973994692798951417438039008912598674383435586869867272599 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120) * (1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000 : Int) = (2604684715944613891225859055496442230203356921034950486499200594446226714641258551960795482242379825037365463225642916601991342663780772508906673411101418330410415334328475673 : Int) * 15555382582931775056407632122006725050628527710443719751174789375584554764014188979390817380298410731462737803996188870218385335698099791604575625069057928069120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) / q11EdgeS000G025082E0LogDown)) + ((q11EdgeS000G025082E0LogK : Rat) * L2.hi)) = N3.frac (2604684715944613891225859055496442230203356921034950486499200594446226714641258551960795482242379825037365463225642916601991342663780772508906673411101418330410415334328475673) (1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930519551925 : Int) * 10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000 ≤ (18232793009611903226056148388333698938858452065414088151485090641293662907244004839167851999643067623940264895928638678539431286215000657907205507537879265693834698557488144209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10087538991319179184933134590367030790327286203866294732999678479216824909197985386883911991811768799751119774183531816217972699210789237010092639496084258414068553059017949184 rfl
  have hInt115 : (18232793009611903226056148388333698938858452065414088151485090641293662907244004839167851999643067623940264895928638678539431286215000657907205507537879265693834698557488144209 : Int) * 1099511627776 < ((1930519551925 : Int)+1) * 10384338195850603618131010518459994826736421010313609910795548022183597883996898923467228094300162803672710860059101304200048193920774320719912469433155584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296799204531424433197875928092964036409134806447315177795869542966772974798913536583316102488394003921591085875569487982075494709985083709819829937071325585931446940982050815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogK : Rat) * L2.lo))) = N3.frac (1930519551925) 1099511627776 := root129_rdn_cert (1930519551925 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930519552138 : Int)-1) * 1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000 < (2604684715944613891225859055496442230203356921034950486499200594446226714641258551960795482242379825037365463225642916601991342663780772508906673411101418330410415334328475673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152045482224237160182347184421765149952866440478316013838199201919101037293400101121044257120347880974863512181196412206397674470753667746878857160353822391733539089047093247 rfl
  have hInt119 : (2604684715944613891225859055496442230203356921034950486499200594446226714641258551960795482242379825037365463225642916601991342663780772508906673411101418330410415334328475673 : Int) * 1099511627776 ≤ (1930519552138 : Int) * 1483476885121514802590144359779999260962345858616229987256506860311942554856699846209604013471451829096101551437014472028578313417253474388558924204736512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331431402897277642407797175358234111009479418137913973418307658392841517563299745088559756351103948121238039255818059822180638946499806641680067044382689608266460910952906752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) / q11EdgeS000G025082E0LogDown)) + ((q11EdgeS000G025082E0LogK : Rat) * L2.hi))) = N3.frac (1930519552138) 1099511627776 := root129_rup_cert (1930519552138 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082E0LogPositive.lo = N3.frac (1930519551925) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082E0LogPositive.hi = N3.frac (965259776069) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930519551925 : Int) * 1099511627776 = (1930519551925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogK : Rat) * L2.lo))) = q11EdgeS000G025082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930519552138 : Int) * 549755813888 = (965259776069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082E0LogY * q11EdgeS000G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082E0LogY) * q11EdgeS000G025082E0LogP6) / ((1 : Rat) - (q11EdgeS000G025082E0LogY ^ 2))))) + ((q11EdgeS000G025082E0LogUp - q11EdgeS000G025082E0LogDown) / q11EdgeS000G025082E0LogDown)) + ((q11EdgeS000G025082E0LogK : Rat) * L2.hi))) = q11EdgeS000G025082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082E0LogValue : QI := ⟨((1930519551925 : Rat) / 1099511627776), ((965259776069 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082E0LogValue_exact : logI q11EdgeS000G025082E0LogArgument = q11EdgeS000G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082E0LogArgument q11EdgeS000G025082E0LogK q11EdgeS000G025082E0LogPositive q11EdgeS000G025082E0LogValue q11EdgeS000G025082E0LogK_exact q11EdgeS000G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0LogArgument = N3.frac (144812272115943368346412443458933231732446001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (144812272115943368346412443458933231732446001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144812272115943368346412443458933231732446000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082E0LogPositive.lo = N3.frac (1930519551925) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082E0LogPositive.hi = N3.frac (965259776069) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G025082E0LogValue.lo = N3.frac (1930519551925) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082E0LogValue.hi = N3.frac (965259776069) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930519551925 : Int) * 1099511627776 = (1930519551925 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082E0LogPositive.lo = q11EdgeS000G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965259776069 : Int) * 549755813888 = (965259776069 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G025082E0LogPositive.hi = q11EdgeS000G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082E0AtanMagnitude : Rat := ((12031712650201017808249 : Rat) / 223970576050000000000)
def q11EdgeS000G025082E0AtanReduced : Rat := ((223970576050000000000 : Rat) / 12031712650201017808249)
def q11EdgeS000G025082E0AtanRatio : Rat := ((223970576050000000000 : Rat) / 12031712650201017808249)
def q11EdgeS000G025082E0AtanDown : Rat := ((10233715673 : Rat) / 549755813888)
def q11EdgeS000G025082E0AtanUp : Rat := ((20467431347 : Rat) / 1099511627776)
def q11EdgeS000G025082E0AtanIndex : Nat := 0
theorem q11EdgeS000G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082E0AtanArgument = q11EdgeS000G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082E0AtanArgument = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (12031712650201017808249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031712650201017808249 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082E0AtanMagnitude = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031712650201017808249 : Int) * 223970576050000000000 = (12031712650201017808249 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082E0AtanArgument = q11EdgeS000G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082E0AtanMagnitude = q11EdgeS000G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G025082E0AtanMagnitude = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (12031712650201017808249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11807742074151017808248 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (12031712650201017808249 : Int) = (223970576050000000000 : Int) * 1 * (12031712650201017808249 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082E0AtanMagnitude) = N3.frac (223970576050000000000) (12031712650201017808249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082E0AtanReduced = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hInt14 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 12031712650201017808249 = (223970576050000000000 : Int) * 12031712650201017808249 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082E0AtanMagnitude) = q11EdgeS000G025082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082E0AtanIndex_exact : atIdx q11EdgeS000G025082E0AtanReduced = q11EdgeS000G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G025082E0AtanReduced = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031712650201017808249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031712650201017808248 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 12031712650201017808249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10239948041801017808248 rfl
  have hBridge13 : q11EdgeS000G025082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082E0AtanIndex]
theorem q11EdgeS000G025082E0AtanRatio_exact : (q11EdgeS000G025082E0AtanReduced - (q11EdgeS000G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082E0AtanReduced * ((q11EdgeS000G025082E0AtanIndex : Rat) / 4)) = q11EdgeS000G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G025082E0AtanReduced = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 12031712650201017808249) * (12031712650201017808249 : Int) = (223970576050000000000 : Int) * 12031712650201017808249 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082E0AtanReduced - ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (12031712650201017808249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031712650201017808249 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082E0AtanReduced * ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082E0AtanReduced * ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (12031712650201017808249 : Int) = (223970576050000000000 : Int) * 12031712650201017808249 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082E0AtanReduced - ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082E0AtanReduced * ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (12031712650201017808249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082E0AtanRatio = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hInt35 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031712650201017808249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 12031712650201017808249 = (223970576050000000000 : Int) * 12031712650201017808249 := rfl
  have hBridge38 : ((q11EdgeS000G025082E0AtanReduced - ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082E0AtanReduced * ((q11EdgeS000G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082E0AtanDown_exact : rdn q11EdgeS000G025082E0AtanRatio = q11EdgeS000G025082E0AtanDown := by
  have hBridge1 : q11EdgeS000G025082E0AtanRatio = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hInt2 : 0 < (12031712650201017808249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20467431346 : Int) * 12031712650201017808249 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3874855275140200026846 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((20467431346 : Int)+1) * 12031712650201017808249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8156857375060817781402 rfl
  have hBridge5 : (rdn q11EdgeS000G025082E0AtanRatio) = N3.frac (20467431346) 1099511627776 := root129_rdn_cert (20467431346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20467431346 : Int) * 549755813888 = (10233715673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082E0AtanRatio) = q11EdgeS000G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082E0AtanUp_exact : rup q11EdgeS000G025082E0AtanRatio = q11EdgeS000G025082E0AtanUp := by
  have hBridge1 : q11EdgeS000G025082E0AtanRatio = N3.frac (223970576050000000000) (12031712650201017808249) := rfl
  have hInt2 : 0 < (12031712650201017808249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20467431347 : Int)-1) * 12031712650201017808249 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3874855275140200026845 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (20467431347 : Int) * 12031712650201017808249 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8156857375060817781403 rfl
  have hBridge5 : (rup q11EdgeS000G025082E0AtanRatio) = N3.frac (20467431347) 1099511627776 := root129_rup_cert (20467431347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082E0AtanUp = N3.frac (20467431347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20467431347 : Int) * 1099511627776 = (20467431347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082E0AtanRatio) = q11EdgeS000G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082E0AtanH0 : Rat := ((8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G025082E0AtanH1 : Rat := ((9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G025082E0AtanH2 : Rat := ((19126906808654111089302726884223750349885203196310803307399701672976833237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G025082E0AtanH3 : Rat := ((9040604838807617479914229199617346546029440531295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G025082E0AtanH4 : Rat := ((3323603443511947977855623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082E0AtanP1 : Rat := ((104728936475805842929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G025082E0AtanP2 : Rat := ((10968150135353375571465787253376219299041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G025082E0AtanP3 : Rat := ((1148682698782524928131642166515249839068485475119360526331089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G025082E0AtanP4 : Rat := ((120300317391652270868881227516508089535601943151717428571615326809716901383519681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G025082E0AtanP5 : Rat := ((12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G025082E0AtanP6 : Rat := ((1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G025082E0AtanH6_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 6 0 = q11EdgeS000G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082E0AtanH5_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 5 1 = q11EdgeS000G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104728936475805842929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH6)) = q11EdgeS000G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 5 0 q11EdgeS000G025082E0AtanH6 q11EdgeS000G025082E0AtanH5 q11EdgeS000G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f08b2f7e45805d9 : q11EdgeS000G025082E0AtanH4 = N3.frac (3323603443511947977855623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanH4_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 4 2 = q11EdgeS000G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH4 = N3.frac (3323603443511947977855623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f08b2f7e45805d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104728936475805842929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-104728936475805842929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH5) = N3.frac (-104728936475805842929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-104728936475805842929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323603443511947977855623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH5)) = N3.frac (3323603443511947977855623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323603443511947977855623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323603443511947977855623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH5)) = q11EdgeS000G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 4 1 q11EdgeS000G025082E0AtanH5 q11EdgeS000G025082E0AtanH4 q11EdgeS000G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22eaac3784457bde : q11EdgeS000G025082E0AtanH3 = N3.frac (9040604838807617479914229199617346546029440531295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanH3_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 3 3 = q11EdgeS000G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH3 = N3.frac (9040604838807617479914229199617346546029440531295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22eaac3784457bde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH4 = N3.frac (3323603443511947977855623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f08b2f7e45805d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-104728936475805842929 : Int) * (3323603443511947977855623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-348077453906332353010100402093519727377439767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH4) = N3.frac (-348077453906332353010100402093519727377439767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-348077453906332353010100402093519727377439767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040604838807617479914229199617346546029440531295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH4)) = N3.frac (9040604838807617479914229199617346546029440531295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040604838807617479914229199617346546029440531295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040604838807617479914229199617346546029440531295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH4)) = q11EdgeS000G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 3 2 q11EdgeS000G025082E0AtanH4 q11EdgeS000G025082E0AtanH3 q11EdgeS000G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_436b49ffed6c686f : q11EdgeS000G025082E0AtanH2 = N3.frac (19126906808654111089302726884223750349885203196310803307399701672976833237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanH2_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 2 4 = q11EdgeS000G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH2 = N3.frac (19126906808654111089302726884223750349885203196310803307399701672976833237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_436b49ffed6c686f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH3 = N3.frac (9040604838807617479914229199617346546029440531295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22eaac3784457bde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-104728936475805842929 : Int) * (9040604838807617479914229199617346546029440531295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-946812929866345893283273201632840861854174909101644702163095078963055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH3) = N3.frac (-946812929866345893283273201632840861854174909101644702163095078963055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-946812929866345893283273201632840861854174909101644702163095078963055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126906808654111089302726884223750349885203196310803307399701672976833237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH3)) = N3.frac (19126906808654111089302726884223750349885203196310803307399701672976833237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126906808654111089302726884223750349885203196310803307399701672976833237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126906808654111089302726884223750349885203196310803307399701672976833237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH3)) = q11EdgeS000G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 2 3 q11EdgeS000G025082E0AtanH3 q11EdgeS000G025082E0AtanH2 q11EdgeS000G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00dad5253be952f0 : q11EdgeS000G025082E0AtanH1 = N3.frac (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanH1_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 1 5 = q11EdgeS000G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH1 = N3.frac (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_00dad5253be952f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH2 = N3.frac (19126906808654111089302726884223750349885203196310803307399701672976833237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_436b49ffed6c686f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-104728936475805842929 : Int) * (19126906808654111089302726884223750349885203196310803307399701672976833237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2003140608142194663124574207330238920079456379962217340894358513674719855194319471019848631173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH2) = N3.frac (-2003140608142194663124574207330238920079456379962217340894358513674719855194319471019848631173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2003140608142194663124574207330238920079456379962217340894358513674719855194319471019848631173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH2)) = N3.frac (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH2)) = q11EdgeS000G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 1 4 q11EdgeS000G025082E0AtanH2 q11EdgeS000G025082E0AtanH1 q11EdgeS000G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6adefd92cf3260e2 : q11EdgeS000G025082E0AtanH0 = N3.frac (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanH0_exact : hsum (-q11EdgeS000G025082E0AtanDown ^ 2) 0 6 = q11EdgeS000G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge8 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (-104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E0AtanH0 = N3.frac (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6adefd92cf3260e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E0AtanH1 = N3.frac (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_00dad5253be952f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-104728936475805842929 : Int) * (9634969619113151341142539764174828715635091337846342272068609770527980683569180037077891129539707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1009060121186420444782270257141593699803814933242413033221453224507649499605984018201471414947737146782084220910681803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH1) = N3.frac (-1009060121186420444782270257141593699803814933242413033221453224507649499605984018201471414947737146782084220910681803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1009060121186420444782270257141593699803814933242413033221453224507649499605984018201471414947737146782084220910681803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH1)) = N3.frac (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082E0AtanDown ^ 2)) * q11EdgeS000G025082E0AtanH1)) = q11EdgeS000G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E0AtanDown ^ 2) 0 5 q11EdgeS000G025082E0AtanH1 q11EdgeS000G025082E0AtanH0 q11EdgeS000G025082E0AtanH1_exact hBridge33
theorem q11EdgeS000G025082E0AtanP0_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa41a2f4a42e8e1d : q11EdgeS000G025082E0AtanP1 = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP1_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP1 = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa41a2f4a42e8e1d
  have hBridge2 : q11EdgeS000G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP0 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104728936475805842929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104728936475805842929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP0 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 0 q11EdgeS000G025082E0AtanP0 q11EdgeS000G025082E0AtanP1 q11EdgeS000G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dd60f05d407c725 : q11EdgeS000G025082E0AtanP2 = N3.frac (10968150135353375571465787253376219299041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP2_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP2 = N3.frac (10968150135353375571465787253376219299041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1dd60f05d407c725
  have hBridge2 : q11EdgeS000G025082E0AtanP1 = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa41a2f4a42e8e1d
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104728936475805842929 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10968150135353375571465787253376219299041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP1 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (10968150135353375571465787253376219299041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10968150135353375571465787253376219299041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10968150135353375571465787253376219299041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP1 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 1 q11EdgeS000G025082E0AtanP1 q11EdgeS000G025082E0AtanP2 q11EdgeS000G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_955fc0aa8acbdbfb : q11EdgeS000G025082E0AtanP3 = N3.frac (1148682698782524928131642166515249839068485475119360526331089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP3_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP3 = N3.frac (1148682698782524928131642166515249839068485475119360526331089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_955fc0aa8acbdbfb
  have hBridge2 : q11EdgeS000G025082E0AtanP2 = N3.frac (10968150135353375571465787253376219299041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1dd60f05d407c725
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10968150135353375571465787253376219299041 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1148682698782524928131642166515249839068485475119360526331089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP2 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (1148682698782524928131642166515249839068485475119360526331089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1148682698782524928131642166515249839068485475119360526331089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1148682698782524928131642166515249839068485475119360526331089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP2 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 2 q11EdgeS000G025082E0AtanP2 q11EdgeS000G025082E0AtanP3 q11EdgeS000G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e831410f0c76db46 : q11EdgeS000G025082E0AtanP4 = N3.frac (120300317391652270868881227516508089535601943151717428571615326809716901383519681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP4_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP4 = N3.frac (120300317391652270868881227516508089535601943151717428571615326809716901383519681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e831410f0c76db46
  have hBridge2 : q11EdgeS000G025082E0AtanP3 = N3.frac (1148682698782524928131642166515249839068485475119360526331089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_955fc0aa8acbdbfb
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1148682698782524928131642166515249839068485475119360526331089 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (120300317391652270868881227516508089535601943151717428571615326809716901383519681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP3 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (120300317391652270868881227516508089535601943151717428571615326809716901383519681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120300317391652270868881227516508089535601943151717428571615326809716901383519681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (120300317391652270868881227516508089535601943151717428571615326809716901383519681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP3 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 3 q11EdgeS000G025082E0AtanP3 q11EdgeS000G025082E0AtanP4 q11EdgeS000G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7403bcc2cee4c234 : q11EdgeS000G025082E0AtanP5 = N3.frac (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP5_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP5 = N3.frac (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7403bcc2cee4c234
  have hBridge2 : q11EdgeS000G025082E0AtanP4 = N3.frac (120300317391652270868881227516508089535601943151717428571615326809716901383519681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e831410f0c76db46
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120300317391652270868881227516508089535601943151717428571615326809716901383519681 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP4 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP4 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 4 q11EdgeS000G025082E0AtanP4 q11EdgeS000G025082E0AtanP5 q11EdgeS000G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c5a051cee19e3fbf : q11EdgeS000G025082E0AtanP6 = N3.frac (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanP6_exact : (q11EdgeS000G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G025082E0AtanP6 = N3.frac (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c5a051cee19e3fbf
  have hBridge2 : q11EdgeS000G025082E0AtanP5 = N3.frac (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7403bcc2cee4c234
  have hBridge3 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10233715673 : Int) * (10233715673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104728936475805842929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E0AtanDown ^ 2) = (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanDown) := pow_two q11EdgeS000G025082E0AtanDown
  have hBridge10 : (q11EdgeS000G025082E0AtanDown ^ 2) = N3.frac (104728936475805842929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12598924298129631531243073837002878346132686429946339583674523013611704558946106776832964127066185649 : Int) * (104728936475805842929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E0AtanP5 * (q11EdgeS000G025082E0AtanDown ^ 2)) = N3.frac (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E0AtanP5 * (q11EdgeS000G025082E0AtanDown ^ 2)) = q11EdgeS000G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E0AtanDown ^ 2) 5 q11EdgeS000G025082E0AtanP5 q11EdgeS000G025082E0AtanP6 q11EdgeS000G025082E0AtanP5_exact hBridge19
def q11EdgeS000G025082E0AtanSeries : QI := ⟨((351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Rat) / (45045 * 2 ^ 507)), ((351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G025082E0AtanShifted : QI := ⟨((351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Rat) / (45045 * 2 ^ 507)), ((351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G025082E0AtanPositive : QI := ⟨((558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G025082E0AtanValue : QI := ⟨((853321879229 : Rat) / 549755813888), ((426660939615 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4d63452237260857 : q11EdgeS000G025082E0AtanSeries.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78094e7d08350274 : q11EdgeS000G025082E0AtanSeries.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanSeries_exact : atser q11EdgeS000G025082E0AtanRatio = q11EdgeS000G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082E0AtanRatio q11EdgeS000G025082E0AtanDown q11EdgeS000G025082E0AtanUp q11EdgeS000G025082E0AtanH0 q11EdgeS000G025082E0AtanP6 q11EdgeS000G025082E0AtanSeries
    q11EdgeS000G025082E0AtanDown_exact q11EdgeS000G025082E0AtanUp_exact q11EdgeS000G025082E0AtanH0_exact q11EdgeS000G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0AtanDown = N3.frac (10233715673) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082E0AtanUp = N3.frac (20467431347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082E0AtanH0 = N3.frac (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6adefd92cf3260e2
  have hBridge7 : q11EdgeS000G025082E0AtanP6 = N3.frac (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c5a051cee19e3fbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10233715673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10233715673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10233715673 : Int) * (8736779833991253289670217662350706203714679165685175040050992092101023610547615441169026213268331155358495738909528834357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (89409720718666626935410915492519844099573242998038939591118240492133304822604180253068273000871961099146435776982161161204651777261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) = N3.frac (89409720718666626935410915492519844099573242998038939591118240492133304822604180253068273000871961099146435776982161161204651777261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10233715673 : Int) * (1319471942482304896009366909154036624336056847110822975772773579371402685278301472449970285587658210110584590495247925921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) = N3.frac (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat)) = N3.frac (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((89409720718666626935410915492519844099573242998038939591118240492133304822604180253068273000871961099146435776982161161204651777261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) - ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat))) = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((89409720718666626935410915492519844099573242998038939591118240492133304822604180253068273000871961099146435776982161161204651777261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13503100697864918139455693293017231773683918175296993855094332265893433148326840145430238620002703840175816586943505531518480659833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (351291589679319716088666068119189090290396184341622887085669405219400020808508952944445431286434631062549907588405113857308653317987518725102315439573779137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) + ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat))) = N3.frac (351291589679319716088666068119189090290396184341622887085669405219400020808508952944445431286434631062549907588405113857308653317987518725102315439573779137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20467431347 : Int) * 549755813888 - (10233715673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G025082E0AtanUp - q11EdgeS000G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((351291589679319716088666068119189090290396184341622887085669405219400020808508952944445431286434631062549907588405113857308653317987518725102315439573779137 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) + ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G025082E0AtanUp - q11EdgeS000G025082E0AtanDown)) = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082E0AtanSeries.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d63452237260857
  have hBridge52 : q11EdgeS000G025082E0AtanSeries.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78094e7d08350274
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) - ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat))) = q11EdgeS000G025082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanH0) + ((q11EdgeS000G025082E0AtanDown * q11EdgeS000G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G025082E0AtanUp - q11EdgeS000G025082E0AtanDown)) = q11EdgeS000G025082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f74db36bdb16ca94 : q11EdgeS000G025082E0AtanShifted.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7dd99b53af65e14 : q11EdgeS000G025082E0AtanShifted.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanShifted_exact : atanS q11EdgeS000G025082E0AtanReduced = q11EdgeS000G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082E0AtanReduced q11EdgeS000G025082E0AtanRatio q11EdgeS000G025082E0AtanIndex q11EdgeS000G025082E0AtanSeries q11EdgeS000G025082E0AtanShifted
    q11EdgeS000G025082E0AtanIndex_exact q11EdgeS000G025082E0AtanRatio_exact q11EdgeS000G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0AtanSeries.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d63452237260857
  have hBridge5 : q11EdgeS000G025082E0AtanSeries.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78094e7d08350274
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082E0AtanSeries.lo) = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082E0AtanSeries.hi) = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082E0AtanShifted.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f74db36bdb16ca94
  have hBridge17 : q11EdgeS000G025082E0AtanShifted.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7dd99b53af65e14
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082E0AtanSeries.lo) = q11EdgeS000G025082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082E0AtanSeries.hi) = q11EdgeS000G025082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_46cf96b02549016d : q11EdgeS000G025082E0AtanPositive.lo = N3.frac (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10ab74d3ddab513e : q11EdgeS000G025082E0AtanPositive.hi = N3.frac (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E0AtanPositive_exact : atanP q11EdgeS000G025082E0AtanMagnitude = q11EdgeS000G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082E0AtanMagnitude q11EdgeS000G025082E0AtanReduced q11EdgeS000G025082E0AtanShifted q11EdgeS000G025082E0AtanPositive
    q11EdgeS000G025082E0AtanReduced_exact q11EdgeS000G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0AtanMagnitude = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (12031712650201017808249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11807742074151017808248 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082E0AtanShifted.lo = N3.frac (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f74db36bdb16ca94
  have hBridge24 : q11EdgeS000G025082E0AtanShifted.hi = N3.frac (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7dd99b53af65e14
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (351291589696485141314372106945188119491572109175905797649187914190402306605179469298832191828221641366809550635389294046806182777011622004456995714429960897 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082E0AtanShifted.hi) = N3.frac (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (351291589679319716088572491631352886407689756387102277669477775666445212641093149221842789794716726060342076034768495119696234909040000231768892368601136447 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082E0AtanShifted.lo) = N3.frac (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082E0AtanPositive.lo = N3.frac (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46cf96b02549016d
  have hBridge46 : q11EdgeS000G025082E0AtanPositive.hi = N3.frac (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10ab74d3ddab513e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082E0AtanShifted.hi) = q11EdgeS000G025082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082E0AtanShifted.lo) = q11EdgeS000G025082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082E0AtanValue_exact : atanI q11EdgeS000G025082E0AtanArgument = q11EdgeS000G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082E0AtanArgument q11EdgeS000G025082E0AtanMagnitude q11EdgeS000G025082E0AtanPositive q11EdgeS000G025082E0AtanValue
    q11EdgeS000G025082E0AtanMagnitude_exact q11EdgeS000G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0AtanArgument = N3.frac (12031712650201017808249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (12031712650201017808249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031712650201017808249 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082E0AtanPositive.lo = N3.frac (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46cf96b02549016d
  have hBridge10 : q11EdgeS000G025082E0AtanPositive.hi = N3.frac (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10ab74d3ddab513e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706643758458 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88790697367739389304596656206162936552726054099060976238342166807814796729076507586757011524937076596116445594985955756045479510861532188887566813195345742201263275114496 rfl
  have hInt13 : (558762852148684519368191294416857183559000051358355716637557477263461068167710087700656574654152568217013107045018437705960983524540814592678753517497962333806241936819971 : Int) * 1099511627776 < ((1706643758458 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271194361061659318055618504666881994627934690441978705017211689822776870407272528850540110811050112756573228932665273244467682894190732288864346090279854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G025082E0AtanPositive.lo) = N3.frac (1706643758458) 1099511627776 := root129_rdn_cert (1706643758458 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706643758460 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88790699348740618334516576169120662095090792703083023048438215250449754535394128938492358591147133866847278928494339686083776145979104466714074250823487210190240871350271 rfl
  have hInt17 : (558762852149011923873351960662713497795185479899934143197370657590703412073485963369555333046930888474472486077883310155698178156257508958138169445219726808088617223993597 : Int) * 1099511627776 ≤ (1706643758460 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 271194359080658089025698584703924269085569951837956658207115641380141912600954907498804763744840055485842395599156889314429386259073160011037838652651712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G025082E0AtanPositive.hi) = N3.frac (1706643758460) 1099511627776 := root129_rup_cert (1706643758460 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082E0AtanValue.lo = N3.frac (853321879229) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082E0AtanValue.hi = N3.frac (426660939615) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706643758458 : Int) * 549755813888 = (853321879229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082E0AtanPositive.lo) = q11EdgeS000G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706643758460 : Int) * 274877906944 = (426660939615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082E0AtanPositive.hi) = q11EdgeS000G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082E0 : EV := ⟨⟨((-246514021707 : Rat) / 1099511627776), ((-123257010725 : Rat) / 549755813888)⟩, ⟨((1930519551925 : Rat) / 2199023255552), ((965259776069 : Rat) / 1099511627776)⟩, ⟨((853321879229 : Rat) / 549755813888), ((426660939615 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G025082E0AtU_exact : edge q11EdgeS000G025082E0U q11EdgeS000G025082Y = q11EdgeS000G025082E0 := by
  refine q11Edge082_exact q11EdgeS000G025082E0U q11EdgeS000G025082Y q11EdgeS000G025082E0LogArgument q11EdgeS000G025082E0AtanArgument q11EdgeS000G025082E0LogValue q11EdgeS000G025082E0AtanValue q11EdgeS000G025082E0
    q11EdgeS000G025082E0LogArgument_exact q11EdgeS000G025082E0AtanArgument_exact q11EdgeS000G025082E0LogValue_exact q11EdgeS000G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E0U = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (5001913114507205005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001913114507205004999 rfl
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (12031712650201017808249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031712650201017808249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082E0LogValue.lo = N3.frac (1930519551925) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082E0LogValue.hi = N3.frac (965259776069) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930519551925 : Int) * (2199023255552 : Int) = (1930519551925 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) = N3.frac (1930519551925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965259776069 : Int) * (1099511627776 : Int) = (965259776069 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) = N3.frac (965259776069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082E0AtanValue.lo = N3.frac (853321879229) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082E0AtanValue.hi = N3.frac (426660939615) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930519551925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268503703627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268503703627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031712650201017808249 : Int) * (-268503703627 : Int) * (10999323261051877710255368437760000 : Int) = (-3230559407554800807559838611819123 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3230559407554800807559838611819123) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (853321879229 : Int) * (4296610648848389730568503296 : Int) = (298623426323418218539765625 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.lo) = N3.frac (298623426323418218539765625) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3230559407554800807559838611819123 : Int) * 4296610648848389730568503296 + (298623426323418218539765625 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (-2466083436166850168098038611819123 : Int) * 10999323261051877710255368437760000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.lo)) = N3.frac (-2466083436166850168098038611819123) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965259776069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134251851707 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134251851707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031712650201017808249 : Int) * (-134251851707 : Int) * (5499661630525938855127684218880000 : Int) = (-1615279702496023006533510909331043 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1615279702496023006533510909331043) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (426660939615 : Int) * (2148305324424194865284251648 : Int) = (149311713161884086282421875 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.hi) = N3.frac (149311713161884086282421875) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1615279702496023006533510909331043 : Int) * 2148305324424194865284251648 + (149311713161884086282421875 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-1233041716801599745650510909331043 : Int) * 5499661630525938855127684218880000 * 2148305324424194865284251648 := rfl
  have hBridge77 : ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.hi)) = N3.frac (-1233041716801599745650510909331043) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-246514021707 : Int) * 10999323261051877710255368437760000 ≤ (-2466083436166850168098038611819123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6007791262827691545107996241559552 rfl
  have hInt80 : (-2466083436166850168098038611819123 : Int) * 1099511627776 < ((-246514021707 : Int)+1) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991531998224186165147372196200447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.lo))) = N3.frac (-246514021707) 1099511627776 := root129_rdn_cert (-246514021707 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-246514021450 : Int)-1) * 5499661630525938855127684218880000 < (-1233041716801599745650510909331043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4472382563839502952317463017029631 rfl
  have hInt84 : (-1233041716801599745650510909331043 : Int) * 1099511627776 ≤ (-246514021450 : Int) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1027279066686435902810221201850368 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.hi))) = N3.frac (-246514021450) 1099511627776 := root129_rup_cert (-246514021450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082E0.g.lo = N3.frac (-246514021707) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-246514021707 : Int) * 1099511627776 = (-246514021707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.lo))) = q11EdgeS000G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082E0.g.hi = N3.frac (-123257010725) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-246514021450 : Int) * 549755813888 = (-123257010725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E0AtanValue.hi))) = q11EdgeS000G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082E0.l.lo = N3.frac (1930519551925) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930519551925 : Int) * 2199023255552 = (1930519551925 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.lo) = q11EdgeS000G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082E0.l.hi = N3.frac (965259776069) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965259776069 : Int) * 1099511627776 = (965259776069 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E0LogValue.hi) = q11EdgeS000G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082E0.a.lo = N3.frac (853321879229) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853321879229 : Int) * 549755813888 = (853321879229 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082E0AtanValue.lo = q11EdgeS000G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082E0.a.hi = N3.frac (426660939615) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426660939615 : Int) * 274877906944 = (426660939615 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G025082E0AtanValue.hi = q11EdgeS000G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082E0_exact : edge (q11EdgeS000G025082X) q11EdgeS000G025082Y = q11EdgeS000G025082E0 := by
  rw [q11EdgeS000G025082E0U_exact]
  exact q11EdgeS000G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
