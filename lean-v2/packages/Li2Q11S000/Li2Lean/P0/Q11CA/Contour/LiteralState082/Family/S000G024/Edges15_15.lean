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
def q11EdgeS000G024082E2U : Rat := ((2028202802944414813721 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082E2LogArgument : Rat := ((4159911328221488373492899832859671129865841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082E2AtanArgument : Rat := ((2028202802944414813721 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082E2U_exact : q11EdgeS000G024082X - 2 = q11EdgeS000G024082E2U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 1 - (2 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (2028202802944414813721 : Int) * 5001765973888747645000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082X - (2 : Rat)) = N3.frac (2028202802944414813721) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082E2U = N3.frac (2028202802944414813721) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2028202802944414813721 : Int) * 5001765973888747645000 = (2028202802944414813721 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - (2 : Rat)) = q11EdgeS000G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082E2LogArgument_exact : q11EdgeS000G024082E2U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082E2LogArgument := by
  have hBridge1 : q11EdgeS000G024082E2U = N3.frac (2028202802944414813721) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2028202802944414813721 : Int) * (2028202802944414813721 : Int) * (25017662857551252188479639546493046025000000 : Int) = (4113606609871580747770399832859671129865841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082E2U * q11EdgeS000G024082E2U) = N3.frac (4113606609871580747770399832859671129865841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2U ^ 2) = (q11EdgeS000G024082E2U * q11EdgeS000G024082E2U) := pow_two q11EdgeS000G024082E2U
  have hBridge8 : (q11EdgeS000G024082E2U ^ 2) = N3.frac (4113606609871580747770399832859671129865841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4113606609871580747770399832859671129865841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082E2U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082E2LogArgument = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 = (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082E2U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082E2AtanArgument_exact : q11EdgeS000G024082E2U / q11EdgeS000G024082Y = q11EdgeS000G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G024082E2U = N3.frac (2028202802944414813721) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2028202802944414813721 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (2028202802944414813721 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082E2U / q11EdgeS000G024082Y) = N3.frac (2028202802944414813721) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082E2AtanArgument = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2028202802944414813721 : Int) * 215185311650000000000 = (2028202802944414813721 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082E2U / q11EdgeS000G024082Y) = q11EdgeS000G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082E2LogK : Int := -3
def q11EdgeS000G024082E2LogDown : Rat := ((1462605328703 : Rat) / 1099511627776)
def q11EdgeS000G024082E2LogUp : Rat := ((22853208261 : Rat) / 17179869184)
def q11EdgeS000G024082E2LogY : Rat := ((363093700927 : Rat) / 2562116956479)
theorem q11EdgeS000G024082E2LogK_exact : logRed q11EdgeS000G024082E2LogArgument = q11EdgeS000G024082E2LogK := by
  have hBridge1 : q11EdgeS000G024082E2LogArgument = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3512606302205795281351269532757488810704239 : Int) * 4159911328221488373492899832859671129865841 + (584072574297946513810352143378696616640512 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082E2LogArgument.num = (4159911328221488373492899832859671129865841 : Int) ∧ q11EdgeS000G024082E2LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-3512606302205795281351269532757488810704239) (584072574297946513810352143378696616640512) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4159911328221488373492899832859671129865841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4159911328221488373492899832859671129865841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4159911328221488373492899832859671129865841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127207857193906523559954943311630753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4159911328221488373492899832859671129865841 : Int) * 8 * (3127207857193906523559954943311630753125000 : Int) = (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G024082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4159911328221488373492899832859671129865841) (3127207857193906523559954943311630753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3127207857193906523559954943311630753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127207857193906523559954943311630753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4159911328221488373492899832859671129865841 : Int) * 3 ≤ (4 : Int) * 3127207857193906523559954943311630753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29097444111160973761120274667509622902477 rfl
  have hBridge43 : (q11EdgeS000G024082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3127207857193906523559954943311630753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127207857193906523559954943311630753124999 rfl
  have hInt46 : (2 : Int) * 3127207857193906523559954943311630753125000 ≤ (4159911328221488373492899832859671129865841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6225318270276652073358789611955751883347523 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4159911328221488373492899832859671129865841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G024082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G024082E2LogDown_exact : rdn (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK) = q11EdgeS000G024082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G024082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G024082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G024082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G024082E2LogArgument = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := rfl
  have hInt11 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3127207857193906523559954943311630753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4159911328221488373492899832859671129865841 : Int) * 8 * (3127207857193906523559954943311630753125000 : Int) = (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK) = N3.frac (4159911328221488373492899832859671129865841) (3127207857193906523559954943311630753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3127207857193906523559954943311630753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1462605328703 : Int) * 3127207857193906523559954943311630753125000 ≤ (4159911328221488373492899832859671129865841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2932954500573032415877907945469856962324616 rfl
  have hInt19 : (4159911328221488373492899832859671129865841 : Int) * 1099511627776 < ((1462605328703 : Int)+1) * 3127207857193906523559954943311630753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194253356620874107682046997841773790800383 rfl
  have hBridge20 : (rdn (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK)) = N3.frac (1462605328703) 1099511627776 := root129_rdn_cert (1462605328703 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G024082E2LogDown = N3.frac (1462605328703) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1462605328703 : Int) * 1099511627776 = (1462605328703 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK)) = q11EdgeS000G024082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G024082E2LogUp_exact : rup (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK) = q11EdgeS000G024082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G024082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G024082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G024082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G024082E2LogArgument = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := rfl
  have hInt18 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127207857193906523559954943311630753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4159911328221488373492899832859671129865841 : Int) * 8 * (3127207857193906523559954943311630753125000 : Int) = (4159911328221488373492899832859671129865841 : Int) * 25017662857551252188479639546493046025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK) = N3.frac (4159911328221488373492899832859671129865841) (3127207857193906523559954943311630753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3127207857193906523559954943311630753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1462605328704 : Int)-1) * 3127207857193906523559954943311630753125000 < (4159911328221488373492899832859671129865841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2932954500573032415877907945469856962324615 rfl
  have hInt26 : (4159911328221488373492899832859671129865841 : Int) * 1099511627776 ≤ (1462605328704 : Int) * 3127207857193906523559954943311630753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194253356620874107682046997841773790800384 rfl
  have hBridge27 : (rup (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK)) = N3.frac (1462605328704) 1099511627776 := root129_rup_cert (1462605328704 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G024082E2LogUp = N3.frac (22853208261) (17179869184) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1462605328704 : Int) * 17179869184 = (22853208261 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G024082E2LogArgument / pow2z q11EdgeS000G024082E2LogK)) = q11EdgeS000G024082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G024082E2LogY_exact : logCoordinate q11EdgeS000G024082E2LogDown = q11EdgeS000G024082E2LogY := by
  have hBridge1 : q11EdgeS000G024082E2LogDown = N3.frac (1462605328703) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1462605328703 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (363093700927 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082E2LogDown - (1 : Rat)) = N3.frac (363093700927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1462605328703 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2562116956479 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082E2LogDown + (1 : Rat)) = N3.frac (2562116956479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363093700927 : Int) * 1099511627776 * (2562116956479 : Int) = (363093700927 : Int) * 1099511627776 * (2562116956479 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082E2LogDown - (1 : Rat)) / (q11EdgeS000G024082E2LogDown + (1 : Rat))) = N3.frac (363093700927) (2562116956479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082E2LogDown = ((q11EdgeS000G024082E2LogDown - (1 : Rat)) / (q11EdgeS000G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082E2LogDown = N3.frac (363093700927) (2562116956479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt23 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363093700927 : Int) * 2562116956479 = (363093700927 : Int) * 2562116956479 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082E2LogDown = q11EdgeS000G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082E2LogH0 : Rat := ((4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412 : Rat) / 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385)
def q11EdgeS000G024082E2LogH1 : Rat := ((241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763 : Rat) / 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985)
def q11EdgeS000G024082E2LogH2 : Rat := ((22098753804311055194710965054506883499662346204655386678591906706593583338592 : Rat) / 108906658646140962312477823942698872798300781974026040190406371580358882691585)
def q11EdgeS000G024082E2LogH3 : Rat := ((481537033218272272483050595668876609055040465802295 : Rat) / 3318077518259210040959328162050373678485539497353037)
def q11EdgeS000G024082E2LogH4 : Rat := ((8155045511813905029642868 : Rat) / 72208876285449353780851851)
def q11EdgeS000G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082E2LogP1 : Rat := ((131837035652865720659329 : Rat) / 6564443298677213980077441)
def q11EdgeS000G024082E2LogP2 : Rat := ((17381003969734987155962010111055005038474730241 : Rat) / 43091915821548182350121144961693164655656357108481)
def q11EdgeS000G024082E2LogP3 : Rat := ((2291460040040552124888804550810801956537051345957493312608743935068289 : Rat) / 282874438041924577435007334916100968307274758374093610884172393715217877121)
def q11EdgeS000G024082E2LogP4 : Rat := ((302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081 : Rat) / 1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361)
def q11EdgeS000G024082E2LogP5 : Rat := ((39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649 : Rat) / 12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201)
def q11EdgeS000G024082E2LogP6 : Rat := ((5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521 : Rat) / 80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641)
theorem q11EdgeS000G024082E2LogH6_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 6 0 = q11EdgeS000G024082E2LogH6 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082E2LogH5_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 5 1 = q11EdgeS000G024082E2LogH5 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6564443298677213980077441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH6)) = q11EdgeS000G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 5 0 q11EdgeS000G024082E2LogH6 q11EdgeS000G024082E2LogH5 q11EdgeS000G024082E2LogH6_exact hBridge32
theorem q11EdgeS000G024082E2LogH4_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 4 2 = q11EdgeS000G024082E2LogH4 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH4 = N3.frac (8155045511813905029642868) (72208876285449353780851851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (1 : Int) * (72208876285449353780851851 : Int) = (131837035652865720659329 : Int) * 6564443298677213980077441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH5) = N3.frac (131837035652865720659329) (72208876285449353780851851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72208876285449353780851851 + (131837035652865720659329 : Int) * 9) * (72208876285449353780851851 : Int) = (8155045511813905029642868 : Int) * 9 * 72208876285449353780851851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH5)) = N3.frac (8155045511813905029642868) (72208876285449353780851851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8155045511813905029642868 : Int) * 72208876285449353780851851 = (8155045511813905029642868 : Int) * 72208876285449353780851851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH5)) = q11EdgeS000G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 4 1 q11EdgeS000G024082E2LogH5 q11EdgeS000G024082E2LogH4 q11EdgeS000G024082E2LogH5_exact hBridge32
theorem q11EdgeS000G024082E2LogH3_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 3 3 = q11EdgeS000G024082E2LogH3 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH3 = N3.frac (481537033218272272483050595668876609055040465802295) (3318077518259210040959328162050373678485539497353037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH4 = N3.frac (8155045511813905029642868) (72208876285449353780851851) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72208876285449353780851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474011074037030005851332594578624811212219928193291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (8155045511813905029642868 : Int) * (474011074037030005851332594578624811212219928193291 : Int) = (1075137025891752375959714441464542548974362515572 : Int) * 6564443298677213980077441 * 72208876285449353780851851 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH4) = N3.frac (1075137025891752375959714441464542548974362515572) (474011074037030005851332594578624811212219928193291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474011074037030005851332594578624811212219928193291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3318077518259210040959328162050373678485539497353037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474011074037030005851332594578624811212219928193291 + (1075137025891752375959714441464542548974362515572 : Int) * 7) * (3318077518259210040959328162050373678485539497353037 : Int) = (481537033218272272483050595668876609055040465802295 : Int) * 7 * 474011074037030005851332594578624811212219928193291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH4)) = N3.frac (481537033218272272483050595668876609055040465802295) (3318077518259210040959328162050373678485539497353037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3318077518259210040959328162050373678485539497353037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3318077518259210040959328162050373678485539497353037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481537033218272272483050595668876609055040465802295 : Int) * 3318077518259210040959328162050373678485539497353037 = (481537033218272272483050595668876609055040465802295 : Int) * 3318077518259210040959328162050373678485539497353037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH4)) = q11EdgeS000G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 3 2 q11EdgeS000G024082E2LogH4 q11EdgeS000G024082E2LogH3 q11EdgeS000G024082E2LogH4_exact hBridge32
theorem q11EdgeS000G024082E2LogH2_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 2 4 = q11EdgeS000G024082E2LogH2 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH2 = N3.frac (22098753804311055194710965054506883499662346204655386678591906706593583338592) (108906658646140962312477823942698872798300781974026040190406371580358882691585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH3 = N3.frac (481537033218272272483050595668876609055040465802295) (3318077518259210040959328162050373678485539497353037) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3318077518259210040959328162050373678485539497353037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21781331729228192462495564788539774559660156394805208038081274316071776538317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (481537033218272272483050595668876609055040465802295 : Int) * (21781331729228192462495564788539774559660156394805208038081274316071776538317 : Int) = (63484415016572546443080053193421788000437961970035728102126478104361360055 : Int) * 6564443298677213980077441 * 3318077518259210040959328162050373678485539497353037 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH3) = N3.frac (63484415016572546443080053193421788000437961970035728102126478104361360055) (21781331729228192462495564788539774559660156394805208038081274316071776538317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21781331729228192462495564788539774559660156394805208038081274316071776538317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108906658646140962312477823942698872798300781974026040190406371580358882691585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21781331729228192462495564788539774559660156394805208038081274316071776538317 + (63484415016572546443080053193421788000437961970035728102126478104361360055 : Int) * 5) * (108906658646140962312477823942698872798300781974026040190406371580358882691585 : Int) = (22098753804311055194710965054506883499662346204655386678591906706593583338592 : Int) * 5 * 21781331729228192462495564788539774559660156394805208038081274316071776538317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH3)) = N3.frac (22098753804311055194710965054506883499662346204655386678591906706593583338592) (108906658646140962312477823942698872798300781974026040190406371580358882691585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108906658646140962312477823942698872798300781974026040190406371580358882691585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108906658646140962312477823942698872798300781974026040190406371580358882691585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22098753804311055194710965054506883499662346204655386678591906706593583338592 : Int) * 108906658646140962312477823942698872798300781974026040190406371580358882691585 = (22098753804311055194710965054506883499662346204655386678591906706593583338592 : Int) * 108906658646140962312477823942698872798300781974026040190406371580358882691585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH3)) = q11EdgeS000G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 2 3 q11EdgeS000G024082E2LogH3 q11EdgeS000G024082E2LogH2 q11EdgeS000G024082E2LogH3_exact hBridge32
theorem q11EdgeS000G024082E2LogH1_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 1 5 = q11EdgeS000G024082E2LogH1 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH1 = N3.frac (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763) (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH2 = N3.frac (22098753804311055194710965054506883499662346204655386678591906706593583338592) (108906658646140962312477823942698872798300781974026040190406371580358882691585) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108906658646140962312477823942698872798300781974026040190406371580358882691585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (22098753804311055194710965054506883499662346204655386678591906706593583338592 : Int) * (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) = (2913434193182858562716666715472119010364968844151415779224536391760458178967742145401510575290524768 : Int) * 6564443298677213980077441 * 108906658646140962312477823942698872798300781974026040190406371580358882691585 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH2) = N3.frac (2913434193182858562716666715472119010364968844151415779224536391760458178967742145401510575290524768) (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 + (2913434193182858562716666715472119010364968844151415779224536391760458178967742145401510575290524768 : Int) * 3) * (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) = (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763 : Int) * 3 * 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH2)) = N3.frac (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763) (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763 : Int) * 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 = (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763 : Int) * 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH2)) = q11EdgeS000G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 1 4 q11EdgeS000G024082E2LogH2 q11EdgeS000G024082E2LogH1 q11EdgeS000G024082E2LogH2_exact hBridge32
theorem q11EdgeS000G024082E2LogH0_exact : hsum (q11EdgeS000G024082E2LogY ^ 2) 0 6 = q11EdgeS000G024082E2LogH0 := by
  have hBridge1 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt2 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge6 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge8 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082E2LogH0 = N3.frac (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412) (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082E2LogH1 = N3.frac (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763) (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985) := rfl
  have hInt19 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131837035652865720659329 : Int) * (241217296036845160354084668860522940560156657101068750049727000383433839250041856427003498106230202763 : Int) * (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) = (31801373257697420507771693603290198040617472608180208465382001130501392295699404947383721550196618349525134920494637717526027 : Int) * 6564443298677213980077441 * 714911585530986905374104006435152464649375064770752002811507391975020143213222342844805962592819033985 := rfl
  have hBridge23 : ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH1) = N3.frac (31801373257697420507771693603290198040617472608180208465382001130501392295699404947383721550196618349525134920494637717526027) (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 + (31801373257697420507771693603290198040617472608180208465382001130501392295699404947383721550196618349525134920494637717526027 : Int) * 1) * (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) = (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412 : Int) * 1 * 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH1)) = N3.frac (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412) (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412 : Int) * 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 = (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412 : Int) * 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082E2LogY ^ 2) * q11EdgeS000G024082E2LogH1)) = q11EdgeS000G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 0 5 q11EdgeS000G024082E2LogH1 q11EdgeS000G024082E2LogH0 q11EdgeS000G024082E2LogH1_exact hBridge32
theorem q11EdgeS000G024082E2LogP0_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082E2LogP0 := by
  have hBridge1 : q11EdgeS000G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082E2LogP1_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082E2LogP1 := by
  have hBridge1 : q11EdgeS000G024082E2LogP1 = N3.frac (131837035652865720659329) (6564443298677213980077441) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131837035652865720659329 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 1 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP0 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131837035652865720659329 : Int) * 6564443298677213980077441 = (131837035652865720659329 : Int) * 6564443298677213980077441 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP0 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 0 q11EdgeS000G024082E2LogP0 q11EdgeS000G024082E2LogP1 q11EdgeS000G024082E2LogP0_exact hBridge19
theorem q11EdgeS000G024082E2LogP2_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082E2LogP2 := by
  have hBridge1 : q11EdgeS000G024082E2LogP2 = N3.frac (17381003969734987155962010111055005038474730241) (43091915821548182350121144961693164655656357108481) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP1 = N3.frac (131837035652865720659329) (6564443298677213980077441) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43091915821548182350121144961693164655656357108481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131837035652865720659329 : Int) * (131837035652865720659329 : Int) * (43091915821548182350121144961693164655656357108481 : Int) = (17381003969734987155962010111055005038474730241 : Int) * 6564443298677213980077441 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP1 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (17381003969734987155962010111055005038474730241) (43091915821548182350121144961693164655656357108481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43091915821548182350121144961693164655656357108481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43091915821548182350121144961693164655656357108481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17381003969734987155962010111055005038474730241 : Int) * 43091915821548182350121144961693164655656357108481 = (17381003969734987155962010111055005038474730241 : Int) * 43091915821548182350121144961693164655656357108481 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP1 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 1 q11EdgeS000G024082E2LogP1 q11EdgeS000G024082E2LogP2 q11EdgeS000G024082E2LogP1_exact hBridge19
theorem q11EdgeS000G024082E2LogP3_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082E2LogP3 := by
  have hBridge1 : q11EdgeS000G024082E2LogP3 = N3.frac (2291460040040552124888804550810801956537051345957493312608743935068289) (282874438041924577435007334916100968307274758374093610884172393715217877121) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP2 = N3.frac (17381003969734987155962010111055005038474730241) (43091915821548182350121144961693164655656357108481) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (43091915821548182350121144961693164655656357108481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282874438041924577435007334916100968307274758374093610884172393715217877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17381003969734987155962010111055005038474730241 : Int) * (131837035652865720659329 : Int) * (282874438041924577435007334916100968307274758374093610884172393715217877121 : Int) = (2291460040040552124888804550810801956537051345957493312608743935068289 : Int) * 43091915821548182350121144961693164655656357108481 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP2 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (2291460040040552124888804550810801956537051345957493312608743935068289) (282874438041924577435007334916100968307274758374093610884172393715217877121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282874438041924577435007334916100968307274758374093610884172393715217877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282874438041924577435007334916100968307274758374093610884172393715217877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2291460040040552124888804550810801956537051345957493312608743935068289 : Int) * 282874438041924577435007334916100968307274758374093610884172393715217877121 = (2291460040040552124888804550810801956537051345957493312608743935068289 : Int) * 282874438041924577435007334916100968307274758374093610884172393715217877121 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP2 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 2 q11EdgeS000G024082E2LogP2 q11EdgeS000G024082E2LogP3 q11EdgeS000G024082E2LogP2_exact hBridge19
theorem q11EdgeS000G024082E2LogP4_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082E2LogP4 := by
  have hBridge1 : q11EdgeS000G024082E2LogP4 = N3.frac (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081) (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP3 = N3.frac (2291460040040552124888804550810801956537051345957493312608743935068289) (282874438041924577435007334916100968307274758374093610884172393715217877121) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (282874438041924577435007334916100968307274758374093610884172393715217877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2291460040040552124888804550810801956537051345957493312608743935068289 : Int) * (131837035652865720659329 : Int) * (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 : Int) = (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081 : Int) * 282874438041924577435007334916100968307274758374093610884172393715217877121 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP3 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081) (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081 : Int) * 1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 = (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081 : Int) * 1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP3 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 3 q11EdgeS000G024082E2LogP3 q11EdgeS000G024082E2LogP4 q11EdgeS000G024082E2LogP3_exact hBridge19
theorem q11EdgeS000G024082E2LogP5_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082E2LogP5 := by
  have hBridge1 : q11EdgeS000G024082E2LogP5 = N3.frac (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649) (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP4 = N3.frac (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081) (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302099298995943382311419645626359470877225135907301131223790403283936540056117277117719918081 : Int) * (131837035652865720659329 : Int) * (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 : Int) = (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649 : Int) * 1856913209171394559413257159571824583504870298105849357951967251883169203151226864531963539202127361 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP4 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649) (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649 : Int) * 12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 = (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649 : Int) * 12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP4 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 4 q11EdgeS000G024082E2LogP4 q11EdgeS000G024082E2LogP5 q11EdgeS000G024082E2LogP4_exact hBridge19
theorem q11EdgeS000G024082E2LogP6_exact : (q11EdgeS000G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082E2LogP6 := by
  have hBridge1 : q11EdgeS000G024082E2LogP6 = N3.frac (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521) (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641) := rfl
  have hBridge2 : q11EdgeS000G024082E2LogP5 = N3.frac (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649) (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201) := rfl
  have hBridge3 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hInt4 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge8 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge10 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge9.trans hBridge8
  have hInt11 : (12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39827876052433929101473694799806555964626241409751199522918426156267806886865331892313981508801417116042239188427649 : Int) * (131837035652865720659329 : Int) * (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 : Int) = (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521 : Int) * 12189601472170360733895352601063820748692839648511782143940643798274659426232693478386957354769611247473055061049058724963201 * 6564443298677213980077441 := rfl
  have hBridge15 : (q11EdgeS000G024082E2LogP5 * (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521) (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521 : Int) * 80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 = (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521 : Int) * 80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 := rfl
  have hBridge19 : (q11EdgeS000G024082E2LogP5 * (q11EdgeS000G024082E2LogY ^ 2)) = q11EdgeS000G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2LogY ^ 2) 5 q11EdgeS000G024082E2LogP5 q11EdgeS000G024082E2LogP6 q11EdgeS000G024082E2LogP5_exact hBridge19
def q11EdgeS000G024082E2LogPositive : QI := ⟨((-986310490603 : Rat) / 549755813888), ((-1972620981163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082E2LogPositive_exact : logPos q11EdgeS000G024082E2LogArgument q11EdgeS000G024082E2LogK = q11EdgeS000G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082E2LogArgument q11EdgeS000G024082E2LogK q11EdgeS000G024082E2LogDown q11EdgeS000G024082E2LogUp q11EdgeS000G024082E2LogY q11EdgeS000G024082E2LogH0 q11EdgeS000G024082E2LogP6 q11EdgeS000G024082E2LogPositive
    q11EdgeS000G024082E2LogDown_exact q11EdgeS000G024082E2LogUp_exact q11EdgeS000G024082E2LogY_exact q11EdgeS000G024082E2LogH0_exact q11EdgeS000G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2LogDown = N3.frac (1462605328703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082E2LogUp = N3.frac (22853208261) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G024082E2LogY = N3.frac (363093700927) (2562116956479) := rfl
  have hBridge7 : q11EdgeS000G024082E2LogH0 = N3.frac (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412) (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385) := rfl
  have hBridge8 : q11EdgeS000G024082E2LogP6 = N3.frac (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521) (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1462605328703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462605328702 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2562116956479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562116956478 rfl
  have hInt15 : (0 : Int) * 2562116956479 ≤ (363093700927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363093700927 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363093700927 : Int) * (4724797940043286303057482445012861186287360737285216333882529863466245271395286394126362303136496948626651333424382246828358412 : Int) * (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) = (1715544370182582674356589016579052542242389393024000557433238674995559004131628065986429643541490137123093422639898406299624263549092647924 : Int) * 2562116956479 * 4692996566785588882549710751409570988246743264677036125417147862335743879099586989178978581586300330277126198503887609110832385 := rfl
  have hBridge21 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0) = N3.frac (1715544370182582674356589016579052542242389393024000557433238674995559004131628065986429643541490137123093422639898406299624263549092647924) (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1715544370182582674356589016579052542242389393024000557433238674995559004131628065986429643541490137123093422639898406299624263549092647924 : Int) * (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) = (3431088740365165348713178033158105084484778786048001114866477349991118008263256131972859287082980274246186845279796812599248527098185295848 : Int) * 1 * 12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) = N3.frac (3431088740365165348713178033158105084484778786048001114866477349991118008263256131972859287082980274246186845279796812599248527098185295848) (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (205015340618503223059741457256643244982221483325102656478814042704506711097231074984352701704535726480605996820238914618842247486994256809119069023094762720895039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363093700927 : Int) * (5250789115102648747441214617939201769019401289883480599267066871152437749941803056173804906989767651415068386064877140048761254159093387521 : Int) * (205015340618503223059741457256643244982221483325102656478814042704506711097231074984352701704535726480605996820238914618842247486994256809119069023094762720895039 : Int) = (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 2562116956479 * 80017947697534626562388032973643603328093425775269685047297217749200729225166536732251316715374544273513480511553180421560846992445652859469855248641 := rfl
  have hBridge31 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) = N3.frac (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967) (205015340618503223059741457256643244982221483325102656478814042704506711097231074984352701704535726480605996820238914618842247486994256809119069023094762720895039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2562116956479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (363093700927 : Int) * (363093700927 : Int) * (6564443298677213980077441 : Int) = (131837035652865720659329 : Int) * 2562116956479 * 2562116956479 := rfl
  have hBridge36 : (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) = N3.frac (131837035652865720659329) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082E2LogY ^ 2) = (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogY) := pow_two q11EdgeS000G024082E2LogY
  have hBridge38 : (q11EdgeS000G024082E2LogY ^ 2) = N3.frac (131837035652865720659329) (6564443298677213980077441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6564443298677213980077441 - (131837035652865720659329 : Int) * 1) * (6564443298677213980077441 : Int) = (6432606263024348259418112 : Int) * 1 * 6564443298677213980077441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2)) = N3.frac (6432606263024348259418112) (6564443298677213980077441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (205015340618503223059741457256643244982221483325102656478814042704506711097231074984352701704535726480605996820238914618842247486994256809119069023094762720895039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6564443298677213980077441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200897913817672679855041987547997846328326022744630318365643317706129650757039745922900162543761879598123892454549308353410773645702095636070343612911058574901248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6432606263024348259418112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 6564443298677213980077441 * (200897913817672679855041987547997846328326022744630318365643317706129650757039745922900162543761879598123892454549308353410773645702095636070343612911058574901248 : Int) = (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 205015340618503223059741457256643244982221483325102656478814042704506711097231074984352701704535726480605996820238914618842247486994256809119069023094762720895039 * (6432606263024348259418112 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))) = N3.frac (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967) (200897913817672679855041987547997846328326022744630318365643317706129650757039745922900162543761879598123892454549308353410773645702095636070343612911058574901248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (200897913817672679855041987547997846328326022744630318365643317706129650757039745922900162543761879598123892454549308353410773645702095636070343612911058574901248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * (100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 : Int) = (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 1 * 200897913817672679855041987547997846328326022744630318365643317706129650757039745922900162543761879598123892454549308353410773645702095636070343612911058574901248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2)))) = N3.frac (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967) (100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G024082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G024082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G024082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G024082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((22853208261 : Int) * 1099511627776 - (1462605328703 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1462605328703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1462605328703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1462605328703 : Int) = (1 : Int) * 1099511627776 * (1462605328703 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) / q11EdgeS000G024082E2LogDown) = N3.frac (1) (1462605328703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3431088740365165348713178033158105084484778786048001114866477349991118008263256131972859287082980274246186845279796812599248527098185295848 : Int) * 100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 - (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415) * (12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080 : Int) = (3678473819799542943234295754625968256987470001263682372103038807236807379947705466558110160725412353782687073285262539554784801915737338539644169569724157890330731 : Int) * 12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 * 100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) = N3.frac (3678473819799542943234295754625968256987470001263682372103038807236807379947705466558110160725412353782687073285262539554784801915737338539644169569724157890330731) (12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3678473819799542943234295754625968256987470001263682372103038807236807379947705466558110160725412353782687073285262539554784801915737338539644169569724157890330731 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080) * (1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000 : Int) = (-2205610467886561028967139968015965948840224703681874559508411208946146509944694807107085821611362921122052202787367919388226113337098736194072595133265954619937941174521062586757 : Int) * 12890949469967330290698527534329861806067586459447112095128779552809985923576717030052760429891387274212949765833580619343857975599217803314513715161792925222830080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogK : Rat) * L2.hi)) = N3.frac (-2205610467886561028967139968015965948840224703681874559508411208946146509944694807107085821611362921122052202787367919388226113337098736194072595133265954619937941174521062586757) (1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3431088740365165348713178033158105084484778786048001114866477349991118008263256131972859287082980274246186845279796812599248527098185295848 : Int) * 100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 + (1906528452589828123208951536999637096189439826009550535388083113914732876204353850533506099830187747472122028911093074707864013014467289326013287931967 : Int) * 12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415) * (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) = (11035421460866655738197054918748797454452130567856915782336470333959246137557460714351682947087036758217305785409321580925896073272267305640072321490202705378606783 : Int) * 12024006080459089047916003503823274179597842133578020144536117415324376983573087155661151710459820194091263070341375724304525901646508772415 * 100448956908836339927520993773998923164163011372315159182821658853064825378519872961450081271880939799061946227274654176705386822851047818035171806455529287450624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) = N3.frac (11035421460866655738197054918748797454452130567856915782336470333959246137557460714351682947087036758217305785409321580925896073272267305640072321490202705378606783) (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1462605328703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11035421460866655738197054918748797454452130567856915782336470333959246137557460714351682947087036758217305785409321580925896073272267305640072321490202705378606783 : Int) * 1462605328703 + (1 : Int) * 38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240) * (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) = (11035421460893096807192883107997693972598149063122202931083165225471674588060953449520205974829409779838614912503420702757037836493533866199358935368013665731804863 : Int) * 38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 * 1462605328703 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) / q11EdgeS000G024082E2LogDown)) = N3.frac (11035421460893096807192883107997693972598149063122202931083165225471674588060953449520205974829409779838614912503420702757037836493533866199358935368013665731804863) (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11035421460893096807192883107997693972598149063122202931083165225471674588060953449520205974829409779838614912503420702757037836493533866199358935368013665731804863 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240) * (3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000 : Int) = (-6616831403517159514207975233432749762428340717267764508467111270242801592567353534306757288789113180121734789007411721577859646980097318262916070651488332429508028479955844436849 : Int) * 38672848409901990872095582602989585418202759378341336285386338658429957770730151090158281289674161822638849297500741858031573926797653409943541145485378775668490240 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) / q11EdgeS000G024082E2LogDown)) + ((q11EdgeS000G024082E2LogK : Rat) * L2.lo)) = N3.frac (-6616831403517159514207975233432749762428340717267764508467111270242801592567353534306757288789113180121734789007411721577859646980097318262916070651488332429508028479955844436849) (3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1972620981206 : Int) * 1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000 ≤ (-2205610467886561028967139968015965948840224703681874559508411208946146509944694807107085821611362921122052202787367919388226113337098736194072595133265954619937941174521062586757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6089310373506564408620687730781325490909250243911096257738819917218628030206175835888060997243615582898698197581303372060857598254626557605367675251741148213178037637709037568 rfl
  have hInt114 : (-2205610467886561028967139968015965948840224703681874559508411208946146509944694807107085821611362921122052202787367919388226113337098736194072595133265954619937941174521062586757 : Int) * 1099511627776 < ((-1972620981206 : Int)+1) * 1229376742359860447950222733910547428709753652519904336464765506058691589696571066861415904034746863766951538642271100935350225028917103129817363277606289408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223287431986353883541602046179766103218844402275993240207026686141472961666364891025527843037503248184052840444689797563289367430662476572211995602354548259786821962362290962431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogK : Rat) * L2.hi))) = N3.frac (-1972620981206) 1099511627776 := root129_rdn_cert (-1972620981206 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1972620981163 : Int)-1) * 3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000 < (-6616831403517159514207975233432749762428340717267764508467111270242801592567353534306757288789113180121734789007411721577859646980097318262916070651488332429508028479955844436849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1823123802398517684151422774112589233820093752318299724859760921638765453772093581218925593862851882761665276424153512380413666931525659897667377278720963879182494635521973682175 rfl
  have hInt118 : (-6616831403517159514207975233432749762428340717267764508467111270242801592567353534306757288789113180121734789007411721577859646980097318262916070651488332429508028479955844436849 : Int) * 1099511627776 ≤ (-1972620981163 : Int) * 3688130227079581343850668201731642286129260957559713009394296518176074769089713200584247712104240591300854615926813302806050675086751309389452089832818868224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865006424681063659699245427619053052309167205241413284534535596537309315317619619365322118241388708539189339502659790425637008155225649491784712554097904344817505364478026317824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) / q11EdgeS000G024082E2LogDown)) + ((q11EdgeS000G024082E2LogK : Rat) * L2.lo))) = N3.frac (-1972620981163) 1099511627776 := root129_rup_cert (-1972620981163 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082E2LogPositive.lo = N3.frac (-986310490603) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G024082E2LogPositive.hi = N3.frac (-1972620981163) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1972620981206 : Int) * 549755813888 = (-986310490603 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogK : Rat) * L2.hi))) = q11EdgeS000G024082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1972620981163 : Int) * 1099511627776 = (-1972620981163 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082E2LogY * q11EdgeS000G024082E2LogP6) / ((1 : Rat) - (q11EdgeS000G024082E2LogY ^ 2))))) + ((q11EdgeS000G024082E2LogUp - q11EdgeS000G024082E2LogDown) / q11EdgeS000G024082E2LogDown)) + ((q11EdgeS000G024082E2LogK : Rat) * L2.lo))) = q11EdgeS000G024082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082E2LogValue : QI := ⟨((-986310490603 : Rat) / 549755813888), ((-1972620981163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082E2LogValue_exact : logI q11EdgeS000G024082E2LogArgument = q11EdgeS000G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082E2LogArgument q11EdgeS000G024082E2LogK q11EdgeS000G024082E2LogPositive q11EdgeS000G024082E2LogValue q11EdgeS000G024082E2LogK_exact q11EdgeS000G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2LogArgument = N3.frac (4159911328221488373492899832859671129865841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (4159911328221488373492899832859671129865841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4159911328221488373492899832859671129865840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082E2LogPositive.lo = N3.frac (-986310490603) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G024082E2LogPositive.hi = N3.frac (-1972620981163) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082E2LogValue.lo = N3.frac (-986310490603) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G024082E2LogValue.hi = N3.frac (-1972620981163) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-986310490603 : Int) * 549755813888 = (-986310490603 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G024082E2LogPositive.lo = q11EdgeS000G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1972620981163 : Int) * 1099511627776 = (-1972620981163 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082E2LogPositive.hi = q11EdgeS000G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082E2AtanMagnitude : Rat := ((2028202802944414813721 : Rat) / 215185311650000000000)
def q11EdgeS000G024082E2AtanReduced : Rat := ((215185311650000000000 : Rat) / 2028202802944414813721)
def q11EdgeS000G024082E2AtanRatio : Rat := ((215185311650000000000 : Rat) / 2028202802944414813721)
def q11EdgeS000G024082E2AtanDown : Rat := ((116654385815 : Rat) / 1099511627776)
def q11EdgeS000G024082E2AtanUp : Rat := ((14581798227 : Rat) / 137438953472)
def q11EdgeS000G024082E2AtanIndex : Nat := 0
theorem q11EdgeS000G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082E2AtanArgument = q11EdgeS000G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082E2AtanArgument = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (2028202802944414813721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028202802944414813721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082E2AtanMagnitude = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2028202802944414813721 : Int) * 215185311650000000000 = (2028202802944414813721 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082E2AtanArgument = q11EdgeS000G024082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082E2AtanMagnitude = q11EdgeS000G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G024082E2AtanMagnitude = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (2028202802944414813721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813017491294414813720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (2028202802944414813721 : Int) = (215185311650000000000 : Int) * 1 * (2028202802944414813721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082E2AtanMagnitude) = N3.frac (215185311650000000000) (2028202802944414813721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082E2AtanReduced = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hInt14 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 2028202802944414813721 = (215185311650000000000 : Int) * 2028202802944414813721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082E2AtanMagnitude) = q11EdgeS000G024082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082E2AtanIndex_exact : atIdx q11EdgeS000G024082E2AtanReduced = q11EdgeS000G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G024082E2AtanReduced = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2028202802944414813721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028202802944414813720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 2028202802944414813721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306720309744414813720 rfl
  have hBridge13 : q11EdgeS000G024082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082E2AtanIndex]
theorem q11EdgeS000G024082E2AtanRatio_exact : (q11EdgeS000G024082E2AtanReduced - (q11EdgeS000G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082E2AtanReduced * ((q11EdgeS000G024082E2AtanIndex : Rat) / 4)) = q11EdgeS000G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G024082E2AtanReduced = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 2028202802944414813721) * (2028202802944414813721 : Int) = (215185311650000000000 : Int) * 2028202802944414813721 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082E2AtanReduced - ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (2028202802944414813721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2028202802944414813721 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082E2AtanReduced * ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082E2AtanReduced * ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (2028202802944414813721 : Int) = (215185311650000000000 : Int) * 2028202802944414813721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082E2AtanReduced - ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082E2AtanReduced * ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (2028202802944414813721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082E2AtanRatio = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hInt35 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2028202802944414813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 2028202802944414813721 = (215185311650000000000 : Int) * 2028202802944414813721 := rfl
  have hBridge38 : ((q11EdgeS000G024082E2AtanReduced - ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082E2AtanReduced * ((q11EdgeS000G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082E2AtanDown_exact : rdn q11EdgeS000G024082E2AtanRatio = q11EdgeS000G024082E2AtanDown := by
  have hBridge1 : q11EdgeS000G024082E2AtanRatio = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hInt2 : 0 < (2028202802944414813721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116654385815 : Int) * 2028202802944414813721 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35172711189110232385 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((116654385815 : Int)+1) * 2028202802944414813721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993030091755304581335 rfl
  have hBridge5 : (rdn q11EdgeS000G024082E2AtanRatio) = N3.frac (116654385815) 1099511627776 := root129_rdn_cert (116654385815 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116654385815 : Int) * 1099511627776 = (116654385815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082E2AtanRatio) = q11EdgeS000G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082E2AtanUp_exact : rup q11EdgeS000G024082E2AtanRatio = q11EdgeS000G024082E2AtanUp := by
  have hBridge1 : q11EdgeS000G024082E2AtanRatio = N3.frac (215185311650000000000) (2028202802944414813721) := rfl
  have hInt2 : 0 < (2028202802944414813721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116654385816 : Int)-1) * 2028202802944414813721 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35172711189110232384 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (116654385816 : Int) * 2028202802944414813721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993030091755304581336 rfl
  have hBridge5 : (rup q11EdgeS000G024082E2AtanRatio) = N3.frac (116654385816) 1099511627776 := root129_rup_cert (116654385816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082E2AtanUp = N3.frac (14581798227) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116654385816 : Int) * 137438953472 = (14581798227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082E2AtanRatio) = q11EdgeS000G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082E2AtanH0 : Rat := ((162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS000G024082E2AtanH1 : Rat := ((44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861 : Rat) / (63 * 2 ^ 320))
def q11EdgeS000G024082E2AtanH2 : Rat := ((110424147207781554634832257720827012520543895139372898676461125433164243263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G024082E2AtanH3 : Rat := ((13039415819908420037990142323038658504407731019709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G024082E2AtanH4 : Rat := ((1197791800381095187530901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082E2AtanP1 : Rat := ((13608245729874873214225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G024082E2AtanP2 : Rat := ((185184351844657720803553119731018382742350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G024082E2AtanP3 : Rat := ((2520034165229709529714335197698623703433682520019092186325687640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G024082E2AtanP4 : Rat := ((34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G024082E2AtanP5 : Rat := ((466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G024082E2AtanP6 : Rat := ((6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G024082E2AtanH6_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 6 0 = q11EdgeS000G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082E2AtanH5_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 5 1 = q11EdgeS000G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13608245729874873214225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH6)) = q11EdgeS000G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 5 0 q11EdgeS000G024082E2AtanH6 q11EdgeS000G024082E2AtanH5 q11EdgeS000G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa15c7b42025fa87 : q11EdgeS000G024082E2AtanH4 = N3.frac (1197791800381095187530901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanH4_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 4 2 = q11EdgeS000G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH4 = N3.frac (1197791800381095187530901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa15c7b42025fa87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13608245729874873214225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1237113248170443019475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH5) = N3.frac (-1237113248170443019475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1237113248170443019475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1197791800381095187530901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH5)) = N3.frac (1197791800381095187530901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1197791800381095187530901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1197791800381095187530901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH5)) = q11EdgeS000G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 4 1 q11EdgeS000G024082E2AtanH5 q11EdgeS000G024082E2AtanH4 q11EdgeS000G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f73fdc5a70cd71b2 : q11EdgeS000G024082E2AtanH3 = N3.frac (13039415819908420037990142323038658504407731019709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanH3_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 3 3 = q11EdgeS000G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH3 = N3.frac (13039415819908420037990142323038658504407731019709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f73fdc5a70cd71b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH4 = N3.frac (1197791800381095187530901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa15c7b42025fa87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-13608245729874873214225 : Int) * (1197791800381095187530901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-16299845152815175120431595915412667499380266725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH4) = N3.frac (-16299845152815175120431595915412667499380266725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-16299845152815175120431595915412667499380266725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13039415819908420037990142323038658504407731019709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH4)) = N3.frac (13039415819908420037990142323038658504407731019709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13039415819908420037990142323038658504407731019709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13039415819908420037990142323038658504407731019709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH4)) = q11EdgeS000G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 3 2 q11EdgeS000G024082E2AtanH4 q11EdgeS000G024082E2AtanH3 q11EdgeS000G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9fe26972bc06913 : q11EdgeS000G024082E2AtanH2 = N3.frac (110424147207781554634832257720827012520543895139372898676461125433164243263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanH2_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 2 4 = q11EdgeS000G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH2 = N3.frac (110424147207781554634832257720827012520543895139372898676461125433164243263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9fe26972bc06913
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH3 = N3.frac (13039415819908420037990142323038658504407731019709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f73fdc5a70cd71b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-13608245729874873214225 : Int) * (13039415819908420037990142323038658504407731019709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-177443574651331625783096965195370795317518072758219137040013049654160525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH3) = N3.frac (-177443574651331625783096965195370795317518072758219137040013049654160525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-177443574651331625783096965195370795317518072758219137040013049654160525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110424147207781554634832257720827012520543895139372898676461125433164243263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH3)) = N3.frac (110424147207781554634832257720827012520543895139372898676461125433164243263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110424147207781554634832257720827012520543895139372898676461125433164243263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110424147207781554634832257720827012520543895139372898676461125433164243263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH3)) = q11EdgeS000G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 2 3 q11EdgeS000G024082E2AtanH3 q11EdgeS000G024082E2AtanH2 q11EdgeS000G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb3c5f161ee58c5d : q11EdgeS000G024082E2AtanH1 = N3.frac (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanH1_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 1 5 = q11EdgeS000G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH1 = N3.frac (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb3c5f161ee58c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH2 = N3.frac (110424147207781554634832257720827012520543895139372898676461125433164243263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9fe26972bc06913
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-13608245729874873214225 : Int) * (110424147207781554634832257720827012520543895139372898676461125433164243263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-300535785943073549004032526679182922187290897391289532907617277045264276299042014128568122403235 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH2) = N3.frac (-300535785943073549004032526679182922187290897391289532907617277045264276299042014128568122403235) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-300535785943073549004032526679182922187290897391289532907617277045264276299042014128568122403235 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH2)) = N3.frac (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH2)) = q11EdgeS000G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 1 4 q11EdgeS000G024082E2AtanH2 q11EdgeS000G024082E2AtanH1 q11EdgeS000G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8716f55cf202ac78 : q11EdgeS000G024082E2AtanH0 = N3.frac (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanH0_exact : hsum (-q11EdgeS000G024082E2AtanDown ^ 2) 0 6 = q11EdgeS000G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge8 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (-13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082E2AtanH0 = N3.frac (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8716f55cf202ac78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082E2AtanH1 = N3.frac (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb3c5f161ee58c5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-13608245729874873214225 : Int) * (44555191968396038181291423302881411484469504072098418635980256487221349965094409536353635703264861 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-606318000847680633568882485407189291993440604789304077167280800723154165966725547737866970919224153313008716269567847725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH1) = N3.frac (-606318000847680633568882485407189291993440604789304077167280800723154165966725547737866970919224153313008716269567847725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-606318000847680633568882485407189291993440604789304077167280800723154165966725547737866970919224153313008716269567847725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH1)) = N3.frac (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082E2AtanDown ^ 2)) * q11EdgeS000G024082E2AtanH1)) = q11EdgeS000G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082E2AtanDown ^ 2) 0 5 q11EdgeS000G024082E2AtanH1 q11EdgeS000G024082E2AtanH0 q11EdgeS000G024082E2AtanH1_exact hBridge33
theorem q11EdgeS000G024082E2AtanP0_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bdb08b59a9721a41 : q11EdgeS000G024082E2AtanP1 = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP1_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP1 = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdb08b59a9721a41
  have hBridge2 : q11EdgeS000G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP0 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13608245729874873214225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13608245729874873214225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP0 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 0 q11EdgeS000G024082E2AtanP0 q11EdgeS000G024082E2AtanP1 q11EdgeS000G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_977202029c7204ec : q11EdgeS000G024082E2AtanP2 = N3.frac (185184351844657720803553119731018382742350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP2_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP2 = N3.frac (185184351844657720803553119731018382742350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_977202029c7204ec
  have hBridge2 : q11EdgeS000G024082E2AtanP1 = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdb08b59a9721a41
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13608245729874873214225 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (185184351844657720803553119731018382742350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP1 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (185184351844657720803553119731018382742350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185184351844657720803553119731018382742350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (185184351844657720803553119731018382742350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP1 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 1 q11EdgeS000G024082E2AtanP1 q11EdgeS000G024082E2AtanP2 q11EdgeS000G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec7ad0950b0f949f : q11EdgeS000G024082E2AtanP3 = N3.frac (2520034165229709529714335197698623703433682520019092186325687640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP3_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP3 = N3.frac (2520034165229709529714335197698623703433682520019092186325687640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec7ad0950b0f949f
  have hBridge2 : q11EdgeS000G024082E2AtanP2 = N3.frac (185184351844657720803553119731018382742350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_977202029c7204ec
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185184351844657720803553119731018382742350625 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2520034165229709529714335197698623703433682520019092186325687640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP2 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (2520034165229709529714335197698623703433682520019092186325687640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2520034165229709529714335197698623703433682520019092186325687640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2520034165229709529714335197698623703433682520019092186325687640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP2 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 2 q11EdgeS000G024082E2AtanP2 q11EdgeS000G024082E2AtanP3 q11EdgeS000G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ffc67e6da5df573 : q11EdgeS000G024082E2AtanP4 = N3.frac (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP4_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP4 = N3.frac (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ffc67e6da5df573
  have hBridge2 : q11EdgeS000G024082E2AtanP3 = N3.frac (2520034165229709529714335197698623703433682520019092186325687640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec7ad0950b0f949f
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2520034165229709529714335197698623703433682520019092186325687640625 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP3 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP3 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 3 q11EdgeS000G024082E2AtanP3 q11EdgeS000G024082E2AtanP4 q11EdgeS000G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d47cd80caee84a66 : q11EdgeS000G024082E2AtanP5 = N3.frac (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP5_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP5 = N3.frac (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47cd80caee84a66
  have hBridge2 : q11EdgeS000G024082E2AtanP4 = N3.frac (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ffc67e6da5df573
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34293244168125985401737031255880960221899218530073567238441112127940580079461950437890625 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP4 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP4 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 4 q11EdgeS000G024082E2AtanP4 q11EdgeS000G024082E2AtanP5 q11EdgeS000G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47ff729a386b1f71 : q11EdgeS000G024082E2AtanP6 = N3.frac (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanP6_exact : (q11EdgeS000G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G024082E2AtanP6 = N3.frac (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47ff729a386b1f71
  have hBridge2 : q11EdgeS000G024082E2AtanP5 = N3.frac (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47cd80caee84a66
  have hBridge3 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116654385815 : Int) * (116654385815 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13608245729874873214225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082E2AtanDown ^ 2) = (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanDown) := pow_two q11EdgeS000G024082E2AtanDown
  have hBridge10 : (q11EdgeS000G024082E2AtanDown ^ 2) = N3.frac (13608245729874873214225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466670893514456839528675421912144687505120796933623617977731730328664133177875572388364659913575642322744140625 : Int) * (13608245729874873214225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082E2AtanP5 * (q11EdgeS000G024082E2AtanDown ^ 2)) = N3.frac (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082E2AtanP5 * (q11EdgeS000G024082E2AtanDown ^ 2)) = q11EdgeS000G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082E2AtanDown ^ 2) 5 q11EdgeS000G024082E2AtanP5 q11EdgeS000G024082E2AtanP6 q11EdgeS000G024082E2AtanP5_exact hBridge19
def q11EdgeS000G024082E2AtanSeries : QI := ⟨((297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Rat) / (819 * 2 ^ 520)), ((297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G024082E2AtanShifted : QI := ⟨((297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Rat) / (819 * 2 ^ 520)), ((297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G024082E2AtanPositive : QI := ⟨((392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Rat) / (78105926513671875 * 2 ^ 520)), ((392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G024082E2AtanValue : QI := ⟨((1610889213515 : Rat) / 1099511627776), ((1610889213517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_24d367092410c1ab : q11EdgeS000G024082E2AtanSeries.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77a2f8ce09f1c583 : q11EdgeS000G024082E2AtanSeries.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanSeries_exact : atser q11EdgeS000G024082E2AtanRatio = q11EdgeS000G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082E2AtanRatio q11EdgeS000G024082E2AtanDown q11EdgeS000G024082E2AtanUp q11EdgeS000G024082E2AtanH0 q11EdgeS000G024082E2AtanP6 q11EdgeS000G024082E2AtanSeries
    q11EdgeS000G024082E2AtanDown_exact q11EdgeS000G024082E2AtanUp_exact q11EdgeS000G024082E2AtanH0_exact q11EdgeS000G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2AtanDown = N3.frac (116654385815) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082E2AtanUp = N3.frac (14581798227) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G024082E2AtanH0 = N3.frac (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8716f55cf202ac78
  have hBridge7 : q11EdgeS000G024082E2AtanP6 = N3.frac (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47ff729a386b1f71
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116654385815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116654385815 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (116654385815 : Int) * (162075424318627560514754025350782558790778024343451777231164258661337646021094269713929790285729459227148891118013524234963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (18906809079595012935580376073094479325352339515784485689971667871518137182928630567694435435813523425395138466930176352493226514249845 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) = N3.frac (18906809079595012935580376073094479325352339515784485689971667871518137182928630567694435435813523425395138466930176352493226514249845) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116654385815 : Int) * (6350572193924998950865181244966703257396635768821923123599208254989375109980721761091195178235973493766903524131499751755879150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) = N3.frac (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat)) = N3.frac (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((18906809079595012935580376073094479325352339515784485689971667871518137182928630567694435435813523425395138466930176352493226514249845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) - ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat))) = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((18906809079595012935580376073094479325352339515784485689971667871518137182928630567694435435813523425395138466930176352493226514249845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (740822098856137826787697081000247828616964401459181768090611971206063462805449173530498537721406943053997861381919134835907050104182376708984375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (297140085617053949403178573909699544537998698649552950489432548590242875088503022933727278161562613235129550115105082955004898949482454924686274945496737070985 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) + ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat))) = N3.frac (297140085617053949403178573909699544537998698649552950489432548590242875088503022933727278161562613235129550115105082955004898949482454924686274945496737070985) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14581798227 : Int) * 1099511627776 - (116654385815 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G024082E2AtanUp - q11EdgeS000G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((297140085617053949403178573909699544537998698649552950489432548590242875088503022933727278161562613235129550115105082955004898949482454924686274945496737070985 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) + ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G024082E2AtanUp - q11EdgeS000G024082E2AtanDown)) = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082E2AtanSeries.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d367092410c1ab
  have hBridge52 : q11EdgeS000G024082E2AtanSeries.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77a2f8ce09f1c583
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) - ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat))) = q11EdgeS000G024082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanH0) + ((q11EdgeS000G024082E2AtanDown * q11EdgeS000G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G024082E2AtanUp - q11EdgeS000G024082E2AtanDown)) = q11EdgeS000G024082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a3b504e4fbc25a7 : q11EdgeS000G024082E2AtanShifted.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a4c81810c3a8ee4 : q11EdgeS000G024082E2AtanShifted.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanShifted_exact : atanS q11EdgeS000G024082E2AtanReduced = q11EdgeS000G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082E2AtanReduced q11EdgeS000G024082E2AtanRatio q11EdgeS000G024082E2AtanIndex q11EdgeS000G024082E2AtanSeries q11EdgeS000G024082E2AtanShifted
    q11EdgeS000G024082E2AtanIndex_exact q11EdgeS000G024082E2AtanRatio_exact q11EdgeS000G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2AtanSeries.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d367092410c1ab
  have hBridge5 : q11EdgeS000G024082E2AtanSeries.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77a2f8ce09f1c583
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082E2AtanSeries.lo) = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082E2AtanSeries.hi) = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082E2AtanShifted.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a3b504e4fbc25a7
  have hBridge17 : q11EdgeS000G024082E2AtanShifted.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4c81810c3a8ee4
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082E2AtanSeries.lo) = q11EdgeS000G024082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082E2AtanSeries.hi) = q11EdgeS000G024082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b20989cca1d57618 : q11EdgeS000G024082E2AtanPositive.lo = N3.frac (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de5cb356cf04706c : q11EdgeS000G024082E2AtanPositive.hi = N3.frac (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082E2AtanPositive_exact : atanP q11EdgeS000G024082E2AtanMagnitude = q11EdgeS000G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082E2AtanMagnitude q11EdgeS000G024082E2AtanReduced q11EdgeS000G024082E2AtanShifted q11EdgeS000G024082E2AtanPositive
    q11EdgeS000G024082E2AtanReduced_exact q11EdgeS000G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2AtanMagnitude = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (2028202802944414813721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813017491294414813720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082E2AtanShifted.lo = N3.frac (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a3b504e4fbc25a7
  have hBridge24 : q11EdgeS000G024082E2AtanShifted.hi = N3.frac (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4c81810c3a8ee4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (297140085619610661465887371547201072669199301853961052368275159962796524638436202387820666204441143933538550039484981211593330973633826816767612051162588725129 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082E2AtanShifted.hi) = N3.frac (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (297140085616960605818722700543524294705792667423147212974848691687463457980131058937413791565697770419376652840280279224470777138493130636373147966031405039735 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082E2AtanShifted.lo) = N3.frac (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082E2AtanPositive.lo = N3.frac (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b20989cca1d57618
  have hBridge46 : q11EdgeS000G024082E2AtanPositive.hi = N3.frac (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de5cb356cf04706c
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082E2AtanShifted.hi) = q11EdgeS000G024082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082E2AtanShifted.lo) = q11EdgeS000G024082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082E2AtanValue_exact : atanI q11EdgeS000G024082E2AtanArgument = q11EdgeS000G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082E2AtanArgument q11EdgeS000G024082E2AtanMagnitude q11EdgeS000G024082E2AtanPositive q11EdgeS000G024082E2AtanValue
    q11EdgeS000G024082E2AtanMagnitude_exact q11EdgeS000G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2AtanArgument = N3.frac (2028202802944414813721) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (2028202802944414813721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028202802944414813721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082E2AtanPositive.lo = N3.frac (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b20989cca1d57618
  have hBridge10 : q11EdgeS000G024082E2AtanPositive.hi = N3.frac (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de5cb356cf04706c
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1610889213515 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138207343811718732833358684949200054555389505828783727910067194951851855487485315806811326787180041955314805257267633787097805922832531359420004278718229963646613522703450112 rfl
  have hInt13 : (392778385532627719372505795017987722096749059193432513745710647950218986503514005608172120633401537597622119110807200512635268982539055463294590664340867227762210901313343687 : Int) * 1099511627776 < ((1610889213515 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129883346974975286320721551220980316011153477742143278348614368095221502438057530238128493774311508515342814172779536028557087388275482331647602130851664436353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G024082E2AtanPositive.lo) = N3.frac (1610889213515) 1099511627776 := root129_rdn_cert (1610889213515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1610889213517 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147995129527003079006767696763459609599279424803724737434658091338483433014964359309348095140788772007618789714436455318633421659418102881183936856837419536898041201645584383 rfl
  have hInt17 : (392778385532880448374621077478466905422977398991113653882981159296308968010246975596335999484982164493610854125098871329861542331606243081285606227882337136819851484630724409 : Int) * 1099511627776 ≤ (1610889213517 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120095561259690940147312539406720760967263558767202268824023471708589924910578486735591725420702778463038829715610714497021471651689910809883669552732474863101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G024082E2AtanPositive.hi) = N3.frac (1610889213517) 1099511627776 := root129_rup_cert (1610889213517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082E2AtanValue.lo = N3.frac (1610889213515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082E2AtanValue.hi = N3.frac (1610889213517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610889213515 : Int) * 1099511627776 = (1610889213515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082E2AtanPositive.lo) = q11EdgeS000G024082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610889213517 : Int) * 1099511627776 = (1610889213517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082E2AtanPositive.hi) = q11EdgeS000G024082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082E2 : EV := ⟨⟨((-776491861029 : Rat) / 1099511627776), ((-194122965255 : Rat) / 274877906944)⟩, ⟨((-986310490603 : Rat) / 1099511627776), ((-1972620981163 : Rat) / 2199023255552)⟩, ⟨((1610889213515 : Rat) / 1099511627776), ((1610889213517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082E2AtU_exact : edge q11EdgeS000G024082E2U q11EdgeS000G024082Y = q11EdgeS000G024082E2 := by
  refine q11Edge082_exact q11EdgeS000G024082E2U q11EdgeS000G024082Y q11EdgeS000G024082E2LogArgument q11EdgeS000G024082E2AtanArgument q11EdgeS000G024082E2LogValue q11EdgeS000G024082E2AtanValue q11EdgeS000G024082E2
    q11EdgeS000G024082E2LogArgument_exact q11EdgeS000G024082E2AtanArgument_exact q11EdgeS000G024082E2LogValue_exact q11EdgeS000G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082E2U = N3.frac (2028202802944414813721) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (2028202802944414813721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028202802944414813721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082E2LogValue.lo = N3.frac (-986310490603) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G024082E2LogValue.hi = N3.frac (-1972620981163) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-986310490603 : Int) * (1099511627776 : Int) = (-986310490603 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) = N3.frac (-986310490603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1972620981163 : Int) * (2199023255552 : Int) = (-1972620981163 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) = N3.frac (-1972620981163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082E2AtanValue.lo = N3.frac (1610889213515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082E2AtanValue.hi = N3.frac (1610889213517) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-986310490603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2085822118379 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2085822118379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2028202802944414813721 : Int) * (-2085822118379 : Int) * (5499499847705026835884036587520000 : Int) = (-4230470266939744805342044895478259 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4230470266939744805342044895478259) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1610889213515 : Int) * (8592968512039104431068807168 : Int) = (541624527256013542108984375 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.lo) = N3.frac (541624527256013542108984375) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4230470266939744805342044895478259 : Int) * 8592968512039104431068807168 + (541624527256013542108984375 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-3883830569495896138392294895478259 : Int) * 5499499847705026835884036587520000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.lo)) = N3.frac (-3883830569495896138392294895478259) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1972620981163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4171644236715 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4171644236715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2028202802944414813721 : Int) * (-4171644236715 : Int) * (2199799939082010734353614635008000 : Int) = (-1692188106758455378031495990793303 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1692188106758455378031495990793303) (2199799939082010734353614635008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1610889213517 : Int) * (8592968512039104431068807168 : Int) = (541624527256685996207890625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.hi) = N3.frac (541624527256685996207890625) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199799939082010734353614635008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1692188106758455378031495990793303 : Int) * 8592968512039104431068807168 + (541624527256685996207890625 : Int) * 2199799939082010734353614635008000) * (2199799939082010734353614635008000 : Int) = (-1553532227780743763002275990793303 : Int) * 2199799939082010734353614635008000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.hi)) = N3.frac (-1553532227780743763002275990793303) (2199799939082010734353614635008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-776491861029 : Int) * 5499499847705026835884036587520000 ≤ (-3883830569495896138392294895478259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556507558438200092614900649558016 rfl
  have hInt80 : (-3883830569495896138392294895478259 : Int) * 1099511627776 < ((-776491861029 : Int)+1) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4942992289266826743269135937961983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.lo))) = N3.frac (-776491861029) 1099511627776 := root129_rdn_cert (-776491861029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199799939082010734353614635008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-776491861020 : Int)-1) * 2199799939082010734353614635008000 < (-1553532227780743763002275990793303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991762574345046005675806133583871 rfl
  have hInt84 : (-1553532227780743763002275990793303 : Int) * 1099511627776 ≤ (-776491861020 : Int) * 2199799939082010734353614635008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208037364736964728677808501424128 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.hi))) = N3.frac (-776491861020) 1099511627776 := root129_rup_cert (-776491861020 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082E2.g.lo = N3.frac (-776491861029) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-776491861029 : Int) * 1099511627776 = (-776491861029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.lo))) = q11EdgeS000G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082E2.g.hi = N3.frac (-194122965255) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-776491861020 : Int) * 274877906944 = (-194122965255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082E2AtanValue.hi))) = q11EdgeS000G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082E2.l.lo = N3.frac (-986310490603) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-986310490603 : Int) * 1099511627776 = (-986310490603 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.lo) = q11EdgeS000G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082E2.l.hi = N3.frac (-1972620981163) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1972620981163 : Int) * 2199023255552 = (-1972620981163 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082E2LogValue.hi) = q11EdgeS000G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082E2.a.lo = N3.frac (1610889213515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1610889213515 : Int) * 1099511627776 = (1610889213515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082E2AtanValue.lo = q11EdgeS000G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082E2.a.hi = N3.frac (1610889213517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1610889213517 : Int) * 1099511627776 = (1610889213517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082E2AtanValue.hi = q11EdgeS000G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082E2_exact : edge (q11EdgeS000G024082X - 2) q11EdgeS000G024082Y = q11EdgeS000G024082E2 := by
  rw [q11EdgeS000G024082E2U_exact]
  exact q11EdgeS000G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
