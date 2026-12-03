/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P00U : Rat := ((10756696889619933195471 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082P00LogArgument : Rat := ((117364349578658749589828286346284885094911841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082P00AtanArgument : Rat := ((10756696889619933195471 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082P00U_exact : q11EdgeS003G012082X - pinnedEdge 0 = q11EdgeS003G012082P00U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (8 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (10756696889619933195471 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 0) = N3.frac (10756696889619933195471) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P00U = N3.frac (10756696889619933195471) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10756696889619933195471 : Int) * 5063226162868732645000 = (10756696889619933195471 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 0) = q11EdgeS003G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P00LogArgument_exact : q11EdgeS003G012082P00U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P00LogArgument := by
  have hBridge1 : q11EdgeS003G012082P00U = N3.frac (10756696889619933195471) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10756696889619933195471 : Int) * (10756696889619933195471 : Int) * (25636259176358429956649613388488696025000000 : Int) = (115706527975159145271605786346284885094911841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082P00U * q11EdgeS003G012082P00U) = N3.frac (115706527975159145271605786346284885094911841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00U ^ 2) = (q11EdgeS003G012082P00U * q11EdgeS003G012082P00U) := pow_two q11EdgeS003G012082P00U
  have hBridge8 : (q11EdgeS003G012082P00U ^ 2) = N3.frac (115706527975159145271605786346284885094911841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115706527975159145271605786346284885094911841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P00U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P00LogArgument = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 = (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P00U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P00AtanArgument_exact : q11EdgeS003G012082P00U / q11EdgeS003G012082Y = q11EdgeS003G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P00U = N3.frac (10756696889619933195471) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10756696889619933195471 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (10756696889619933195471 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P00U / q11EdgeS003G012082Y) = N3.frac (10756696889619933195471) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P00AtanArgument = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10756696889619933195471 : Int) * 1287564213350000000000 = (10756696889619933195471 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P00U / q11EdgeS003G012082Y) = q11EdgeS003G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P00LogK : Int := 2
def q11EdgeS003G012082P00LogDown : Rat := ((629203865901 : Rat) / 549755813888)
def q11EdgeS003G012082P00LogUp : Rat := ((1258407731803 : Rat) / 1099511627776)
def q11EdgeS003G012082P00LogY : Rat := ((79448052013 : Rat) / 1178959679789)
theorem q11EdgeS003G012082P00LogK_exact : logRed q11EdgeS003G012082P00LogArgument = q11EdgeS003G012082P00LogK := by
  have hBridge1 : q11EdgeS003G012082P00LogArgument = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11824209073801105133241055884974579965729761 : Int) * 117364349578658749589828286346284885094911841 + (-54131946384303443889553180379015903214708701 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P00LogArgument.num = (117364349578658749589828286346284885094911841 : Int) ∧ q11EdgeS003G012082P00LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (11824209073801105133241055884974579965729761) (-54131946384303443889553180379015903214708701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117364349578658749589828286346284885094911841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117364349578658749589828286346284885094911841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117364349578658749589828286346284885094911841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117364349578658749589828286346284885094911841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P00LogArgument / pow2z (2 : Int)) = N3.frac (117364349578658749589828286346284885094911841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102545036705433719826598453553954784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102545036705433719826598453553954784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117364349578658749589828286346284885094911841 : Int) * 3 ≤ (4 : Int) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58087098085758630536908955176964481115264477 rfl
  have hBridge42 : (q11EdgeS003G012082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102545036705433719826598453553954784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102545036705433719826598453553954784099999999 rfl
  have hInt45 : (2 : Int) * 102545036705433719826598453553954784100000000 ≤ (117364349578658749589828286346284885094911841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147002975325108809116287951930945087084735523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117364349578658749589828286346284885094911841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G012082P00LogDown_exact : rdn (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK) = q11EdgeS003G012082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogArgument = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117364349578658749589828286346284885094911841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK) = N3.frac (117364349578658749589828286346284885094911841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1258407731802 : Int) * 102545036705433719826598453553954784100000000 ≤ (117364349578658749589828286346284885094911841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64899336699554767059243934784024604926895616 rfl
  have hInt18 : (117364349578658749589828286346284885094911841 : Int) * 1099511627776 < ((1258407731802 : Int)+1) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37645700005878952767354518769930179173104383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK)) = N3.frac (1258407731802) 1099511627776 := root129_rdn_cert (1258407731802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P00LogDown = N3.frac (629203865901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1258407731802 : Int) * 549755813888 = (629203865901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK)) = q11EdgeS003G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P00LogUp_exact : rup (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK) = q11EdgeS003G012082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogArgument = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117364349578658749589828286346284885094911841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (117364349578658749589828286346284885094911841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK) = N3.frac (117364349578658749589828286346284885094911841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1258407731803 : Int)-1) * 102545036705433719826598453553954784100000000 < (117364349578658749589828286346284885094911841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64899336699554767059243934784024604926895615 rfl
  have hInt18 : (117364349578658749589828286346284885094911841 : Int) * 1099511627776 ≤ (1258407731803 : Int) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37645700005878952767354518769930179173104384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK)) = N3.frac (1258407731803) 1099511627776 := root129_rup_cert (1258407731803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P00LogUp = N3.frac (1258407731803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1258407731803 : Int) * 1099511627776 = (1258407731803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P00LogArgument / pow2z q11EdgeS003G012082P00LogK)) = q11EdgeS003G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P00LogY_exact : logCoordinate q11EdgeS003G012082P00LogDown = q11EdgeS003G012082P00LogY := by
  have hBridge1 : q11EdgeS003G012082P00LogDown = N3.frac (629203865901) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((629203865901 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (79448052013 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P00LogDown - (1 : Rat)) = N3.frac (79448052013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((629203865901 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1178959679789 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P00LogDown + (1 : Rat)) = N3.frac (1178959679789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79448052013 : Int) * 549755813888 * (1178959679789 : Int) = (79448052013 : Int) * 549755813888 * (1178959679789 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P00LogDown - (1 : Rat)) / (q11EdgeS003G012082P00LogDown + (1 : Rat))) = N3.frac (79448052013) (1178959679789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P00LogDown = ((q11EdgeS003G012082P00LogDown - (1 : Rat)) / (q11EdgeS003G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P00LogDown = N3.frac (79448052013) (1178959679789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt23 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79448052013 : Int) * 1178959679789 = (79448052013 : Int) * 1178959679789 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P00LogDown = q11EdgeS003G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P00LogH0 : Rat := ((1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308 : Rat) / 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315)
def q11EdgeS003G012082P00LogH1 : Rat := ((392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497 : Rat) / 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515)
def q11EdgeS003G012082P00LogH2 : Rat := ((169724947719213034951020262116081197115849693117315961112006278737298657568 : Rat) / 845871259703338596553618134198997652025064683162732969235773913957029119715)
def q11EdgeS003G012082P00LogH3 : Rat := ((17449188593193074336641582165130394897982971862525 : Rat) / 121712829763359262842169556199231467108979149364783)
def q11EdgeS003G012082P00LogH4 : Rat := ((1395110284451630795099932 : Rat) / 12509513339113632735760689)
def q11EdgeS003G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P00LogP1 : Rat := ((6311992968660353352169 : Rat) / 1389945926568181415084521)
def q11EdgeS003G012082P00LogP2 : Rat := ((39841255236417740455007977644904835337004561 : Rat) / 1931949678783480362574119939670340747761573799441)
def q11EdgeS003G012082P00LogP3 : Rat := ((251477722914871261712448654795225643037821021173714976667592242809 : Rat) / 2685305586359805068424184553012690958809729152897564981700869568117552761)
def q11EdgeS003G012082P00LogP4 : Rat := ((1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721 : Rat) / 3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481)
def q11EdgeS003G012082P00LogP5 : Rat := ((10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849 : Rat) / 5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601)
def q11EdgeS003G012082P00LogP6 : Rat := ((63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481 : Rat) / 7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121)
theorem q11EdgeS003G012082P00LogH6_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 6 0 = q11EdgeS003G012082P00LogH6 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P00LogH5_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 5 1 = q11EdgeS003G012082P00LogH5 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1389945926568181415084521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH6)) = q11EdgeS003G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 5 0 q11EdgeS003G012082P00LogH6 q11EdgeS003G012082P00LogH5 q11EdgeS003G012082P00LogH6_exact hBridge32
theorem q11EdgeS003G012082P00LogH4_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 4 2 = q11EdgeS003G012082P00LogH4 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH4 = N3.frac (1395110284451630795099932) (12509513339113632735760689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (1 : Int) * (1389945926568181415084521 : Int) = (573817542605486668379 : Int) * 1389945926568181415084521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH5) = N3.frac (573817542605486668379) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12509513339113632735760689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1389945926568181415084521 + (573817542605486668379 : Int) * 9) * (12509513339113632735760689 : Int) = (1395110284451630795099932 : Int) * 9 * 1389945926568181415084521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH5)) = N3.frac (1395110284451630795099932) (12509513339113632735760689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12509513339113632735760689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12509513339113632735760689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1395110284451630795099932 : Int) * 12509513339113632735760689 = (1395110284451630795099932 : Int) * 12509513339113632735760689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH5)) = q11EdgeS003G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 4 1 q11EdgeS003G012082P00LogH5 q11EdgeS003G012082P00LogH4 q11EdgeS003G012082P00LogH5_exact hBridge32
theorem q11EdgeS003G012082P00LogH3_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 3 3 = q11EdgeS003G012082P00LogH3 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH3 = N3.frac (17449188593193074336641582165130394897982971862525) (121712829763359262842169556199231467108979149364783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH4 = N3.frac (1395110284451630795099932) (12509513339113632735760689) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12509513339113632735760689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17387547109051323263167079457033066729854164194969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (1395110284451630795099932 : Int) * (17387547109051323263167079457033066729854164194969 : Int) = (8805926305964439067786101156761166875543952508 : Int) * 1389945926568181415084521 * 12509513339113632735760689 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH4) = N3.frac (8805926305964439067786101156761166875543952508) (17387547109051323263167079457033066729854164194969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17387547109051323263167079457033066729854164194969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121712829763359262842169556199231467108979149364783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17387547109051323263167079457033066729854164194969 + (8805926305964439067786101156761166875543952508 : Int) * 7) * (121712829763359262842169556199231467108979149364783 : Int) = (17449188593193074336641582165130394897982971862525 : Int) * 7 * 17387547109051323263167079457033066729854164194969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH4)) = N3.frac (17449188593193074336641582165130394897982971862525) (121712829763359262842169556199231467108979149364783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121712829763359262842169556199231467108979149364783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121712829763359262842169556199231467108979149364783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17449188593193074336641582165130394897982971862525 : Int) * 121712829763359262842169556199231467108979149364783 = (17449188593193074336641582165130394897982971862525 : Int) * 121712829763359262842169556199231467108979149364783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH4)) = q11EdgeS003G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 3 2 q11EdgeS003G012082P00LogH4 q11EdgeS003G012082P00LogH3 q11EdgeS003G012082P00LogH4_exact hBridge32
theorem q11EdgeS003G012082P00LogH2_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 2 4 = q11EdgeS003G012082P00LogH2 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH2 = N3.frac (169724947719213034951020262116081197115849693117315961112006278737298657568) (845871259703338596553618134198997652025064683162732969235773913957029119715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH3 = N3.frac (17449188593193074336641582165130394897982971862525) (121712829763359262842169556199231467108979149364783) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121712829763359262842169556199231467108979149364783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169174251940667719310723626839799530405012936632546593847154782791405823943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (17449188593193074336641582165130394897982971862525 : Int) * (169174251940667719310723626839799530405012936632546593847154782791405823943 : Int) = (110139155709063128059327055256333342167351296953873452970299189178566725 : Int) * 1389945926568181415084521 * 121712829763359262842169556199231467108979149364783 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH3) = N3.frac (110139155709063128059327055256333342167351296953873452970299189178566725) (169174251940667719310723626839799530405012936632546593847154782791405823943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169174251940667719310723626839799530405012936632546593847154782791405823943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (845871259703338596553618134198997652025064683162732969235773913957029119715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169174251940667719310723626839799530405012936632546593847154782791405823943 + (110139155709063128059327055256333342167351296953873452970299189178566725 : Int) * 5) * (845871259703338596553618134198997652025064683162732969235773913957029119715 : Int) = (169724947719213034951020262116081197115849693117315961112006278737298657568 : Int) * 5 * 169174251940667719310723626839799530405012936632546593847154782791405823943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH3)) = N3.frac (169724947719213034951020262116081197115849693117315961112006278737298657568) (845871259703338596553618134198997652025064683162732969235773913957029119715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (845871259703338596553618134198997652025064683162732969235773913957029119715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (845871259703338596553618134198997652025064683162732969235773913957029119715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169724947719213034951020262116081197115849693117315961112006278737298657568 : Int) * 845871259703338596553618134198997652025064683162732969235773913957029119715 = (169724947719213034951020262116081197115849693117315961112006278737298657568 : Int) * 845871259703338596553618134198997652025064683162732969235773913957029119715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH3)) = q11EdgeS003G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 2 3 q11EdgeS003G012082P00LogH3 q11EdgeS003G012082P00LogH2 q11EdgeS003G012082P00LogH3_exact hBridge32
theorem q11EdgeS003G012082P00LogH1_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 1 5 = q11EdgeS003G012082P00LogH1 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH1 = N3.frac (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497) (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH2 = N3.frac (169724947719213034951020262116081197115849693117315961112006278737298657568) (845871259703338596553618134198997652025064683162732969235773913957029119715) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (845871259703338596553618134198997652025064683162732969235773913957029119715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (169724947719213034951020262116081197115849693117315961112006278737298657568 : Int) * (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) = (1071302676609918753277868717498767704727260400218698145063914614061918436922206538880732441064992 : Int) * 1389945926568181415084521 * 845871259703338596553618134198997652025064683162732969235773913957029119715 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH2) = N3.frac (1071302676609918753277868717498767704727260400218698145063914614061918436922206538880732441064992) (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 + (1071302676609918753277868717498767704727260400218698145063914614061918436922206538880732441064992 : Int) * 3) * (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) = (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497 : Int) * 3 * 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH2)) = N3.frac (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497) (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497 : Int) * 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 = (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497 : Int) * 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH2)) = q11EdgeS003G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 1 4 q11EdgeS003G012082P00LogH2 q11EdgeS003G012082P00LogH1 q11EdgeS003G012082P00LogH2_exact hBridge32
theorem q11EdgeS003G012082P00LogH0_exact : hsum (q11EdgeS003G012082P00LogY ^ 2) 0 6 = q11EdgeS003G012082P00LogH0 := by
  have hBridge1 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt2 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge6 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge8 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P00LogH0 = N3.frac (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308) (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P00LogH1 = N3.frac (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497) (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515) := rfl
  have hInt19 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6311992968660353352169 : Int) * (392976406618527178818554020365816373069380274426363309247692604938987921222322350708025784091875497 : Int) * (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) = (2480464315425555498653463945031628374755171605911786201613499247410075636992169121799650030551741280092659713922142902993 : Int) * 1389945926568181415084521 * 1175715311825751780195828454944952816093959042078433833307886070974778008356200432507435154952431515 := rfl
  have hBridge23 : ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH1) = N3.frac (2480464315425555498653463945031628374755171605911786201613499247410075636992169121799650030551741280092659713922142902993) (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 + (2480464315425555498653463945031628374755171605911786201613499247410075636992169121799650030551741280092659713922142902993 : Int) * 1) * (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) = (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308 : Int) * 1 * 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH1)) = N3.frac (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308) (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308 : Int) * 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 = (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308 : Int) * 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P00LogY ^ 2) * q11EdgeS003G012082P00LogH1)) = q11EdgeS003G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 0 5 q11EdgeS003G012082P00LogH1 q11EdgeS003G012082P00LogH0 q11EdgeS003G012082P00LogH1_exact hBridge32
theorem q11EdgeS003G012082P00LogP0_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P00LogP0 := by
  have hBridge1 : q11EdgeS003G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P00LogP1_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P00LogP1 := by
  have hBridge1 : q11EdgeS003G012082P00LogP1 = N3.frac (6311992968660353352169) (1389945926568181415084521) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6311992968660353352169 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP0 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6311992968660353352169 : Int) * 1389945926568181415084521 = (6311992968660353352169 : Int) * 1389945926568181415084521 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP0 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 0 q11EdgeS003G012082P00LogP0 q11EdgeS003G012082P00LogP1 q11EdgeS003G012082P00LogP0_exact hBridge19
theorem q11EdgeS003G012082P00LogP2_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P00LogP2 := by
  have hBridge1 : q11EdgeS003G012082P00LogP2 = N3.frac (39841255236417740455007977644904835337004561) (1931949678783480362574119939670340747761573799441) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP1 = N3.frac (6311992968660353352169) (1389945926568181415084521) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1931949678783480362574119939670340747761573799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6311992968660353352169 : Int) * (6311992968660353352169 : Int) * (1931949678783480362574119939670340747761573799441 : Int) = (39841255236417740455007977644904835337004561 : Int) * 1389945926568181415084521 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP1 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (39841255236417740455007977644904835337004561) (1931949678783480362574119939670340747761573799441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1931949678783480362574119939670340747761573799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1931949678783480362574119939670340747761573799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39841255236417740455007977644904835337004561 : Int) * 1931949678783480362574119939670340747761573799441 = (39841255236417740455007977644904835337004561 : Int) * 1931949678783480362574119939670340747761573799441 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP1 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 1 q11EdgeS003G012082P00LogP1 q11EdgeS003G012082P00LogP2 q11EdgeS003G012082P00LogP1_exact hBridge19
theorem q11EdgeS003G012082P00LogP3_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P00LogP3 := by
  have hBridge1 : q11EdgeS003G012082P00LogP3 = N3.frac (251477722914871261712448654795225643037821021173714976667592242809) (2685305586359805068424184553012690958809729152897564981700869568117552761) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP2 = N3.frac (39841255236417740455007977644904835337004561) (1931949678783480362574119939670340747761573799441) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (1931949678783480362574119939670340747761573799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2685305586359805068424184553012690958809729152897564981700869568117552761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39841255236417740455007977644904835337004561 : Int) * (6311992968660353352169 : Int) * (2685305586359805068424184553012690958809729152897564981700869568117552761 : Int) = (251477722914871261712448654795225643037821021173714976667592242809 : Int) * 1931949678783480362574119939670340747761573799441 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP2 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (251477722914871261712448654795225643037821021173714976667592242809) (2685305586359805068424184553012690958809729152897564981700869568117552761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2685305586359805068424184553012690958809729152897564981700869568117552761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2685305586359805068424184553012690958809729152897564981700869568117552761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251477722914871261712448654795225643037821021173714976667592242809 : Int) * 2685305586359805068424184553012690958809729152897564981700869568117552761 = (251477722914871261712448654795225643037821021173714976667592242809 : Int) * 2685305586359805068424184553012690958809729152897564981700869568117552761 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP2 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 2 q11EdgeS003G012082P00LogP2 q11EdgeS003G012082P00LogP3 q11EdgeS003G012082P00LogP2_exact hBridge19
theorem q11EdgeS003G012082P00LogP4_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P00LogP4 := by
  have hBridge1 : q11EdgeS003G012082P00LogP4 = N3.frac (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721) (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP3 = N3.frac (251477722914871261712448654795225643037821021173714976667592242809) (2685305586359805068424184553012690958809729152897564981700869568117552761) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (2685305586359805068424184553012690958809729152897564981700869568117552761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251477722914871261712448654795225643037821021173714976667592242809 : Int) * (6311992968660353352169 : Int) * (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 : Int) = (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721 : Int) * 2685305586359805068424184553012690958809729152897564981700869568117552761 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP3 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721) (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721 : Int) * 3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 = (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721 : Int) * 3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP3 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 3 q11EdgeS003G012082P00LogP3 q11EdgeS003G012082P00LogP4 q11EdgeS003G012082P00LogP3_exact hBridge19
theorem q11EdgeS003G012082P00LogP5_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P00LogP5 := by
  have hBridge1 : q11EdgeS003G012082P00LogP5 = N3.frac (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849) (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP4 = N3.frac (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721) (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1587325618813384023876925730621421711379326393327841746943643721815160725476944134802721 : Int) * (6311992968660353352169 : Int) * (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 : Int) = (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849 : Int) * 3732429561351592953002630015698262908234790609772805820025035145951676217003810896849000491912481 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP4 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849) (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849 : Int) * 5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 = (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849 : Int) * 5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP4 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 4 q11EdgeS003G012082P00LogP4 q11EdgeS003G012082P00LogP5 q11EdgeS003G012082P00LogP4_exact hBridge19
theorem q11EdgeS003G012082P00LogP6_exact : (q11EdgeS003G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P00LogP6 := by
  have hBridge1 : q11EdgeS003G012082P00LogP6 = N3.frac (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481) (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121) := rfl
  have hBridge2 : q11EdgeS003G012082P00LogP5 = N3.frac (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849) (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601) := rfl
  have hBridge3 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hInt4 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge8 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge10 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge9.trans hBridge8
  have hInt11 : (5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10019188144924524256361849741350513954094939093852074221884331557386818837028122523477833040005248229852451849 : Int) * (6311992968660353352169 : Int) * (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 : Int) = (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481 : Int) * 5187875265003310788508361133101177383599505583316458595289225195593014876061429792719728432207212156145509881317549806601 * 1389945926568181415084521 := rfl
  have hBridge15 : (q11EdgeS003G012082P00LogP5 * (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481) (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481 : Int) * 7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 = (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481 : Int) * 7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 := rfl
  have hBridge19 : (q11EdgeS003G012082P00LogP5 * (q11EdgeS003G012082P00LogY ^ 2)) = q11EdgeS003G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00LogY ^ 2) 5 q11EdgeS003G012082P00LogP5 q11EdgeS003G012082P00LogP6 q11EdgeS003G012082P00LogP5_exact hBridge19
def q11EdgeS003G012082P00LogPositive : QI := ⟨((1672660070015 : Rat) / 1099511627776), ((1672660070017 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P00LogPositive_exact : logPos q11EdgeS003G012082P00LogArgument q11EdgeS003G012082P00LogK = q11EdgeS003G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P00LogArgument q11EdgeS003G012082P00LogK q11EdgeS003G012082P00LogDown q11EdgeS003G012082P00LogUp q11EdgeS003G012082P00LogY q11EdgeS003G012082P00LogH0 q11EdgeS003G012082P00LogP6 q11EdgeS003G012082P00LogPositive
    q11EdgeS003G012082P00LogDown_exact q11EdgeS003G012082P00LogUp_exact q11EdgeS003G012082P00LogY_exact q11EdgeS003G012082P00LogH0_exact q11EdgeS003G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00LogDown = N3.frac (629203865901) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082P00LogUp = N3.frac (1258407731803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P00LogY = N3.frac (79448052013) (1178959679789) := rfl
  have hBridge7 : q11EdgeS003G012082P00LogH0 = N3.frac (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308) (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315) := rfl
  have hBridge8 : q11EdgeS003G012082P00LogP6 = N3.frac (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481) (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (629203865901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629203865900 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1178959679789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1178959679788 rfl
  have hInt15 : (0 : Int) * 1178959679789 ≤ (79448052013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79448052013 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79448052013 : Int) * (1636661172791468453878787220871902504208599430350596243717719435859209761596342553828514106175823570465928272328950331982308 : Int) * (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) = (130029541983594166126410578721190629364629758944376341196447798229883514484383553127133040989961035549488440024317674621024023379786004 : Int) * 1178959679789 * 1634180708476042898380133756926870875833844258744684457516105936611799685959350384706714456145271829185835612615028189079315 := rfl
  have hBridge21 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0) = N3.frac (130029541983594166126410578721190629364629758944376341196447798229883514484383553127133040989961035549488440024317674621024023379786004) (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (130029541983594166126410578721190629364629758944376341196447798229883514484383553127133040989961035549488440024317674621024023379786004 : Int) * (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) = (260059083967188332252821157442381258729259517888752682392895596459767028968767106254266081979922071098976880048635349242048046759572008 : Int) * 1 * 1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) = N3.frac (260059083967188332252821157442381258729259517888752682392895596459767028968767106254266081979922071098976880048635349242048046759572008) (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8501320378985045477019707314327902257616248327420022578253372878077972739615788879801805192137433704126679032868178705926463589946533804898511838595210701469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79448052013 : Int) * (63241045122448766474414239007063162302379427867580188535851077011041199598909665599281131862494227962054693298382617826750812210481 : Int) * (8501320378985045477019707314327902257616248327420022578253372878077972739615788879801805192137433704126679032868178705926463589946533804898511838595210701469 : Int) = (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 1178959679789 * 7210866092135176516350609682663516449229417496455374682538301001178898883857110825279161011063021830789816865632614394900210011652373147618723121 := rfl
  have hBridge31 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) = N3.frac (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253) (8501320378985045477019707314327902257616248327420022578253372878077972739615788879801805192137433704126679032868178705926463589946533804898511838595210701469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1178959679789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (79448052013 : Int) * (79448052013 : Int) * (1389945926568181415084521 : Int) = (6311992968660353352169 : Int) * 1178959679789 * 1178959679789 := rfl
  have hBridge36 : (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) = N3.frac (6311992968660353352169) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082P00LogY ^ 2) = (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogY) := pow_two q11EdgeS003G012082P00LogY
  have hBridge38 : (q11EdgeS003G012082P00LogY ^ 2) = N3.frac (6311992968660353352169) (1389945926568181415084521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1389945926568181415084521 - (6311992968660353352169 : Int) * 1) * (1389945926568181415084521 : Int) = (1383633933599521061732352 : Int) * 1 * 1389945926568181415084521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2)) = N3.frac (1383633933599521061732352) (1389945926568181415084521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8501320378985045477019707314327902257616248327420022578253372878077972739615788879801805192137433704126679032868178705926463589946533804898511838595210701469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1389945926568181415084521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8462714363146018256670100642577680496156654589374576709748109328342624504708459373410010179672445297000013159438403528806039613620074401645127397551298838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1383633933599521061732352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 1389945926568181415084521 * (8462714363146018256670100642577680496156654589374576709748109328342624504708459373410010179672445297000013159438403528806039613620074401645127397551298838528 : Int) = (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 8501320378985045477019707314327902257616248327420022578253372878077972739615788879801805192137433704126679032868178705926463589946533804898511838595210701469 * (1383633933599521061732352 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))) = N3.frac (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253) (8462714363146018256670100642577680496156654589374576709748109328342624504708459373410010179672445297000013159438403528806039613620074401645127397551298838528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8462714363146018256670100642577680496156654589374576709748109328342624504708459373410010179672445297000013159438403528806039613620074401645127397551298838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * (4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 : Int) = (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 1 * 8462714363146018256670100642577680496156654589374576709748109328342624504708459373410010179672445297000013159438403528806039613620074401645127397551298838528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2)))) = N3.frac (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253) (4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G012082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G012082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G012082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1258407731803 : Int) * 549755813888 - (629203865901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1258407731802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (629203865901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1258407731802 : Int) = (1 : Int) * 1099511627776 * (629203865901 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) / q11EdgeS003G012082P00LogDown) = N3.frac (1) (1258407731802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((260059083967188332252821157442381258729259517888752682392895596459767028968767106254266081979922071098976880048635349242048046759572008 : Int) * 4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 - (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535) * (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) = (59971095552967627980298783766794352695954838833273188868911040431897486289746668207720121497427662772398331008352777850190500355199747966069790943305294300571 : Int) * 1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 * 4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) = N3.frac (59971095552967627980298783766794352695954838833273188868911040431897486289746668207720121497427662772398331008352777850190500355199747966069790943305294300571) (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59971095552967627980298783766794352695954838833273188868911040431897486289746668207720121497427662772398331008352777850190500355199747966069790943305294300571 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) * (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Int) = (64458016264566733932426603030391693134068088292191164248141835958680634941920690137146648615442295505473074659319794937287396752765526780356645291628597423617122408631166123 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogK : Rat) * L2.lo)) = N3.frac (64458016264566733932426603030391693134068088292191164248141835958680634941920690137146648615442295505473074659319794937287396752765526780356645291628597423617122408631166123) (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((260059083967188332252821157442381258729259517888752682392895596459767028968767106254266081979922071098976880048635349242048046759572008 : Int) * 4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 + (5024377842244789552786953094340967592975701618884692495244642681595269801020089850620124179620952987041600263520664749874799551288289991748253 : Int) * 1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535) * (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) = (59971095552968683099645655172600437956104650436467713766251006217321487664709803214378335716296292998476051408480056586245839694797221673975561484203561433701 : Int) * 1926633164782276693652069960865493248462819005658529251139033429338049289357646488824282037895286959003295058423006282726157759123464535 * 4231357181573009128335050321288840248078327294687288354874054664171312252354229686705005089836222648500006579719201764403019806810037200822563698775649419264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) = N3.frac (59971095552968683099645655172600437956104650436467713766251006217321487664709803214378335716296292998476051408480056586245839694797221673975561484203561433701) (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1258407731802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((59971095552968683099645655172600437956104650436467713766251006217321487664709803214378335716296292998476051408480056586245839694797221673975561484203561433701 : Int) * 1258407731802 + (1 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) * (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) = (59971095553321742360835153086612540410915158953035462455371886092611152489373596222430693370356219221129512322035446240951555804378507105406896985175970921061 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 * 1258407731802 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) / q11EdgeS003G012082P00LogDown)) = N3.frac (59971095553321742360835153086612540410915158953035462455371886092611152489373596222430693370356219221129512322035446240951555804378507105406896985175970921061) (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((59971095553321742360835153086612540410915158953035462455371886092611152489373596222430693370356219221129512322035446240951555804378507105406896985175970921061 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720) * (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Int) = (64458016264600504911490109569540836317958495919986663099780371877164178028368451624553050006082835121384485218263378916602778454322666321015762055821253409703275284220812117 : Int) * 444292504065165958475180283735328226048224365942165277261775739737987786497194117104025534432803378092500690870516185262317079715053906086369188371443189022720 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) / q11EdgeS003G012082P00LogDown)) + ((q11EdgeS003G012082P00LogK : Rat) * L2.hi)) = N3.frac (64458016264600504911490109569540836317958495919986663099780371877164178028368451624553050006082835121384485218263378916602778454322666321015762055821253409703275284220812117) (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1672660070015 : Int) * 42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 ≤ (64458016264566733932426603030391693134068088292191164248141835958680634941920690137146648615442295505473074659319794937287396752765526780356645291628597423617122408631166123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37075634272850388766911809062020870057959640653188252802314178244019159579316030086182373910073398523945835584277295441506745239723762391775808375224005299099295904797032448 rfl
  have hInt114 : (64458016264566733932426603030391693134068088292191164248141835958680634941920690137146648615442295505473074659319794937287396752765526780356645291628597423617122408631166123 : Int) * 1099511627776 < ((1672660070015 : Int)+1) * 42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5295400737026430698265754007830836069991444050463678699243719298742431997946287295106682336951459768872299760277241879804926943795019850652893823895866700900704095202967551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogK : Rat) * L2.lo))) = N3.frac (1672660070015) 1099511627776 := root129_rdn_cert (1672660070015 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1672660070017 : Int)-1) * 42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 < (64458016264600504911490109569540836317958495919986663099780371877164178028368451624553050006082835121384485218263378916602778454322666321015762055821253409703275284220812117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31836183424678860240028938147206555159604240760561673802039985149266886611669030170503082048817393707421716288133606874050203280683389481264239902480488912254178579334561791 rfl
  have hInt118 : (64458016264600504911490109569540836317958495919986663099780371877164178028368451624553050006082835121384485218263378916602778454322666321015762055821253409703275284220812117 : Int) * 1099511627776 ≤ (1672660070017 : Int) * 42371035009876819465177563069851706127951084703651931501557897542761591577262317381289056247024858292818135344554537321311672183518782242428702199119872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10534851585197959225148624922645150968346843943090257699517912393494704965593287210785974198207464585396419056420930447261468902835392761164462296639383087745821420665438208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) / q11EdgeS003G012082P00LogDown)) + ((q11EdgeS003G012082P00LogK : Rat) * L2.hi))) = N3.frac (1672660070017) 1099511627776 := root129_rup_cert (1672660070017 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082P00LogPositive.lo = N3.frac (1672660070015) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G012082P00LogPositive.hi = N3.frac (1672660070017) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1672660070015 : Int) * 1099511627776 = (1672660070015 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogK : Rat) * L2.lo))) = q11EdgeS003G012082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1672660070017 : Int) * 1099511627776 = (1672660070017 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P00LogY * q11EdgeS003G012082P00LogP6) / ((1 : Rat) - (q11EdgeS003G012082P00LogY ^ 2))))) + ((q11EdgeS003G012082P00LogUp - q11EdgeS003G012082P00LogDown) / q11EdgeS003G012082P00LogDown)) + ((q11EdgeS003G012082P00LogK : Rat) * L2.hi))) = q11EdgeS003G012082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082P00LogValue : QI := ⟨((1672660070015 : Rat) / 1099511627776), ((1672660070017 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P00LogValue_exact : logI q11EdgeS003G012082P00LogArgument = q11EdgeS003G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P00LogArgument q11EdgeS003G012082P00LogK q11EdgeS003G012082P00LogPositive q11EdgeS003G012082P00LogValue q11EdgeS003G012082P00LogK_exact q11EdgeS003G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00LogArgument = N3.frac (117364349578658749589828286346284885094911841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (117364349578658749589828286346284885094911841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117364349578658749589828286346284885094911840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P00LogPositive.lo = N3.frac (1672660070015) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G012082P00LogPositive.hi = N3.frac (1672660070017) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P00LogValue.lo = N3.frac (1672660070015) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G012082P00LogValue.hi = N3.frac (1672660070017) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1672660070015 : Int) * 1099511627776 = (1672660070015 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G012082P00LogPositive.lo = q11EdgeS003G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1672660070017 : Int) * 1099511627776 = (1672660070017 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P00LogPositive.hi = q11EdgeS003G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P00AtanMagnitude : Rat := ((10756696889619933195471 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082P00AtanReduced : Rat := ((1287564213350000000000 : Rat) / 10756696889619933195471)
def q11EdgeS003G012082P00AtanRatio : Rat := ((1287564213350000000000 : Rat) / 10756696889619933195471)
def q11EdgeS003G012082P00AtanDown : Rat := ((131610273917 : Rat) / 1099511627776)
def q11EdgeS003G012082P00AtanUp : Rat := ((65805136959 : Rat) / 549755813888)
def q11EdgeS003G012082P00AtanIndex : Nat := 0
theorem q11EdgeS003G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P00AtanArgument = q11EdgeS003G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P00AtanArgument = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (10756696889619933195471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10756696889619933195471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P00AtanMagnitude = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10756696889619933195471 : Int) * 1287564213350000000000 = (10756696889619933195471 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P00AtanArgument = q11EdgeS003G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P00AtanMagnitude = q11EdgeS003G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P00AtanMagnitude = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (10756696889619933195471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469132676269933195470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (10756696889619933195471 : Int) = (1287564213350000000000 : Int) * 1 * (10756696889619933195471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P00AtanMagnitude) = N3.frac (1287564213350000000000) (10756696889619933195471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P00AtanReduced = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hInt14 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 10756696889619933195471 = (1287564213350000000000 : Int) * 10756696889619933195471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P00AtanMagnitude) = q11EdgeS003G012082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P00AtanIndex_exact : atIdx q11EdgeS003G012082P00AtanReduced = q11EdgeS003G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P00AtanReduced = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10756696889619933195471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10756696889619933195470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 10756696889619933195471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456183182819933195470 rfl
  have hBridge13 : q11EdgeS003G012082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082P00AtanIndex]
theorem q11EdgeS003G012082P00AtanRatio_exact : (q11EdgeS003G012082P00AtanReduced - (q11EdgeS003G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P00AtanReduced * ((q11EdgeS003G012082P00AtanIndex : Rat) / 4)) = q11EdgeS003G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P00AtanReduced = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 10756696889619933195471) * (10756696889619933195471 : Int) = (1287564213350000000000 : Int) * 10756696889619933195471 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082P00AtanReduced - ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (10756696889619933195471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10756696889619933195471 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082P00AtanReduced * ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P00AtanReduced * ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (10756696889619933195471 : Int) = (1287564213350000000000 : Int) * 10756696889619933195471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P00AtanReduced - ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P00AtanReduced * ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (10756696889619933195471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P00AtanRatio = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hInt35 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10756696889619933195471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 10756696889619933195471 = (1287564213350000000000 : Int) * 10756696889619933195471 := rfl
  have hBridge38 : ((q11EdgeS003G012082P00AtanReduced - ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P00AtanReduced * ((q11EdgeS003G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P00AtanDown_exact : rdn q11EdgeS003G012082P00AtanRatio = q11EdgeS003G012082P00AtanDown := by
  have hBridge1 : q11EdgeS003G012082P00AtanRatio = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hInt2 : 0 < (10756696889619933195471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131610273917 : Int) * 10756696889619933195471 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1562128130420586170093 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((131610273917 : Int)+1) * 10756696889619933195471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9194568759199347025377 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P00AtanRatio) = N3.frac (131610273917) 1099511627776 := root129_rdn_cert (131610273917 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131610273917 : Int) * 1099511627776 = (131610273917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P00AtanRatio) = q11EdgeS003G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P00AtanUp_exact : rup q11EdgeS003G012082P00AtanRatio = q11EdgeS003G012082P00AtanUp := by
  have hBridge1 : q11EdgeS003G012082P00AtanRatio = N3.frac (1287564213350000000000) (10756696889619933195471) := rfl
  have hInt2 : 0 < (10756696889619933195471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131610273918 : Int)-1) * 10756696889619933195471 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562128130420586170092 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (131610273918 : Int) * 10756696889619933195471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9194568759199347025378 rfl
  have hBridge5 : (rup q11EdgeS003G012082P00AtanRatio) = N3.frac (131610273918) 1099511627776 := root129_rup_cert (131610273918 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P00AtanUp = N3.frac (65805136959) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131610273918 : Int) * 549755813888 = (65805136959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P00AtanRatio) = q11EdgeS003G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P00AtanH0 : Rat := ((8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G012082P00AtanH1 : Rat := ((2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G012082P00AtanH2 : Rat := ((1212032069297719890244027707437326944146925742879967106564000943218417250813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082P00AtanH3 : Rat := ((143095174234882377695927837073061017995875874843119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082P00AtanH4 : Rat := ((13142292637956350987061935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P00AtanP1 : Rat := ((17321264200507770522889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P00AtanP2 : Rat := ((300026193503792094760122863451514968472906321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P00AtanP3 : Rat := ((5196832964751851032367340549264906882574540630731706192443683281369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P00AtanP4 : Rat := ((90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P00AtanP5 : Rat := ((1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P00AtanP6 : Rat := ((27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P00AtanH6_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 6 0 = q11EdgeS003G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P00AtanH5_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 5 1 = q11EdgeS003G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17321264200507770522889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH6)) = q11EdgeS003G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 5 0 q11EdgeS003G012082P00AtanH6 q11EdgeS003G012082P00AtanH5 q11EdgeS003G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bf40c2ad0aec67a : q11EdgeS003G012082P00AtanH4 = N3.frac (13142292637956350987061935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanH4_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 4 2 = q11EdgeS003G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH4 = N3.frac (13142292637956350987061935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf40c2ad0aec67a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17321264200507770522889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17321264200507770522889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH5) = N3.frac (-17321264200507770522889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17321264200507770522889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142292637956350987061935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH5)) = N3.frac (13142292637956350987061935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142292637956350987061935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142292637956350987061935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH5)) = q11EdgeS003G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 4 1 q11EdgeS003G012082P00AtanH5 q11EdgeS003G012082P00AtanH4 q11EdgeS003G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_070634b7f903cbac : q11EdgeS003G012082P00AtanH3 = N3.frac (143095174234882377695927837073061017995875874843119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanH3_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 3 3 = q11EdgeS003G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH3 = N3.frac (143095174234882377695927837073061017995875874843119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_070634b7f903cbac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH4 = N3.frac (13142292637956350987061935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf40c2ad0aec67a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17321264200507770522889 : Int) * (13142292637956350987061935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227641122982430172319565909407285850008778130215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH4) = N3.frac (-227641122982430172319565909407285850008778130215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227641122982430172319565909407285850008778130215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143095174234882377695927837073061017995875874843119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH4)) = N3.frac (143095174234882377695927837073061017995875874843119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143095174234882377695927837073061017995875874843119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143095174234882377695927837073061017995875874843119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH4)) = q11EdgeS003G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 3 2 q11EdgeS003G012082P00AtanH4 q11EdgeS003G012082P00AtanH3 q11EdgeS003G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_707f0c574af35a3f : q11EdgeS003G012082P00AtanH2 = N3.frac (1212032069297719890244027707437326944146925742879967106564000943218417250813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanH2_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 2 4 = q11EdgeS003G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH2 = N3.frac (1212032069297719890244027707437326944146925742879967106564000943218417250813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_707f0c574af35a3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH3 = N3.frac (143095174234882377695927837073061017995875874843119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_070634b7f903cbac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17321264200507770522889 : Int) * (143095174234882377695927837073061017995875874843119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2478589318740090031439492115503117464304119530967366282854430855473650791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH3) = N3.frac (-2478589318740090031439492115503117464304119530967366282854430855473650791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2478589318740090031439492115503117464304119530967366282854430855473650791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212032069297719890244027707437326944146925742879967106564000943218417250813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH3)) = N3.frac (1212032069297719890244027707437326944146925742879967106564000943218417250813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212032069297719890244027707437326944146925742879967106564000943218417250813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212032069297719890244027707437326944146925742879967106564000943218417250813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH3)) = q11EdgeS003G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 2 3 q11EdgeS003G012082P00AtanH3 q11EdgeS003G012082P00AtanH2 q11EdgeS003G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_920f7c51e8983fa9 : q11EdgeS003G012082P00AtanH1 = N3.frac (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanH1_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 1 5 = q11EdgeS003G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH1 = N3.frac (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_920f7c51e8983fa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH2 = N3.frac (1212032069297719890244027707437326944146925742879967106564000943218417250813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_707f0c574af35a3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17321264200507770522889 : Int) * (1212032069297719890244027707437326944146925742879967106564000943218417250813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20993927691793948834097346304326910580162399826831112122608630212998526650251542720580294870358757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH2) = N3.frac (-20993927691793948834097346304326910580162399826831112122608630212998526650251542720580294870358757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20993927691793948834097346304326910580162399826831112122608630212998526650251542720580294870358757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH2)) = N3.frac (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH2)) = q11EdgeS003G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 1 4 q11EdgeS003G012082P00AtanH2 q11EdgeS003G012082P00AtanH1 q11EdgeS003G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ff02e1cd659df44 : q11EdgeS003G012082P00AtanH0 = N3.frac (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanH0_exact : hsum (-q11EdgeS003G012082P00AtanDown ^ 2) 0 6 = q11EdgeS003G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge8 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (-17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P00AtanH0 = N3.frac (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ff02e1cd659df44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P00AtanH1 = N3.frac (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_920f7c51e8983fa9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17321264200507770522889 : Int) * (2446071098796857196332152724321505781785961323495102837166224426821665256626388292555940915541386523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42369043755486708428200239250094007109893920793805637962236391462130351394203633590859251433108920024170215821303767624947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH1) = N3.frac (-42369043755486708428200239250094007109893920793805637962236391462130351394203633590859251433108920024170215821303767624947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42369043755486708428200239250094007109893920793805637962236391462130351394203633590859251433108920024170215821303767624947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH1)) = N3.frac (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P00AtanDown ^ 2)) * q11EdgeS003G012082P00AtanH1)) = q11EdgeS003G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P00AtanDown ^ 2) 0 5 q11EdgeS003G012082P00AtanH1 q11EdgeS003G012082P00AtanH0 q11EdgeS003G012082P00AtanH1_exact hBridge33
theorem q11EdgeS003G012082P00AtanP0_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_255dfa40d16d0685 : q11EdgeS003G012082P00AtanP1 = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP1_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP1 = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_255dfa40d16d0685
  have hBridge2 : q11EdgeS003G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP0 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17321264200507770522889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17321264200507770522889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP0 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 0 q11EdgeS003G012082P00AtanP0 q11EdgeS003G012082P00AtanP1 q11EdgeS003G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e165a62004e497bf : q11EdgeS003G012082P00AtanP2 = N3.frac (300026193503792094760122863451514968472906321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP2_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP2 = N3.frac (300026193503792094760122863451514968472906321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e165a62004e497bf
  have hBridge2 : q11EdgeS003G012082P00AtanP1 = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_255dfa40d16d0685
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17321264200507770522889 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (300026193503792094760122863451514968472906321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP1 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (300026193503792094760122863451514968472906321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300026193503792094760122863451514968472906321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (300026193503792094760122863451514968472906321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP1 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 1 q11EdgeS003G012082P00AtanP1 q11EdgeS003G012082P00AtanP2 q11EdgeS003G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_11ae77358ecb41d6 : q11EdgeS003G012082P00AtanP3 = N3.frac (5196832964751851032367340549264906882574540630731706192443683281369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP3_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP3 = N3.frac (5196832964751851032367340549264906882574540630731706192443683281369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11ae77358ecb41d6
  have hBridge2 : q11EdgeS003G012082P00AtanP2 = N3.frac (300026193503792094760122863451514968472906321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e165a62004e497bf
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300026193503792094760122863451514968472906321 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5196832964751851032367340549264906882574540630731706192443683281369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP2 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (5196832964751851032367340549264906882574540630731706192443683281369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5196832964751851032367340549264906882574540630731706192443683281369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5196832964751851032367340549264906882574540630731706192443683281369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP2 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 2 q11EdgeS003G012082P00AtanP2 q11EdgeS003G012082P00AtanP3 q11EdgeS003G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b07ff29aa8a56c3 : q11EdgeS003G012082P00AtanP4 = N3.frac (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP4_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP4 = N3.frac (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b07ff29aa8a56c3
  have hBridge2 : q11EdgeS003G012082P00AtanP3 = N3.frac (5196832964751851032367340549264906882574540630731706192443683281369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11ae77358ecb41d6
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5196832964751851032367340549264906882574540630731706192443683281369 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP3 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP3 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 3 q11EdgeS003G012082P00AtanP3 q11EdgeS003G012082P00AtanP4 q11EdgeS003G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69a366511bc1df82 : q11EdgeS003G012082P00AtanP5 = N3.frac (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP5_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP5 = N3.frac (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69a366511bc1df82
  have hBridge2 : q11EdgeS003G012082P00AtanP4 = N3.frac (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b07ff29aa8a56c3
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90015716788374897762556296610026366875698568690881291694678696053723635010265844441755041 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP4 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP4 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 4 q11EdgeS003G012082P00AtanP4 q11EdgeS003G012082P00AtanP5 q11EdgeS003G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d71231134bc5a7bb : q11EdgeS003G012082P00AtanP6 = N3.frac (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanP6_exact : (q11EdgeS003G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P00AtanP6 = N3.frac (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d71231134bc5a7bb
  have hBridge2 : q11EdgeS003G012082P00AtanP5 = N3.frac (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69a366511bc1df82
  have hBridge3 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131610273917 : Int) * (131610273917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17321264200507770522889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P00AtanDown ^ 2) = (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanDown) := pow_two q11EdgeS003G012082P00AtanDown
  have hBridge10 : (q11EdgeS003G012082P00AtanDown ^ 2) = N3.frac (17321264200507770522889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1559186012689524420375087738549286196515075934285153395772113106148079210231232354796401051557919291473421633449 : Int) * (17321264200507770522889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P00AtanP5 * (q11EdgeS003G012082P00AtanDown ^ 2)) = N3.frac (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P00AtanP5 * (q11EdgeS003G012082P00AtanDown ^ 2)) = q11EdgeS003G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P00AtanDown ^ 2) 5 q11EdgeS003G012082P00AtanP5 q11EdgeS003G012082P00AtanP6 q11EdgeS003G012082P00AtanP5_exact hBridge19
def q11EdgeS003G012082P00AtanSeries : QI := ⟨((18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Rat) / (45045 * 2 ^ 520)), ((18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082P00AtanShifted : QI := ⟨((18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Rat) / (45045 * 2 ^ 520)), ((18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082P00AtanPositive : QI := ⟨((4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G012082P00AtanValue : QI := ⟨((1596121765901 : Rat) / 1099511627776), ((99757610369 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_d149fe2519f1cce5 : q11EdgeS003G012082P00AtanSeries.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f41ffd81455ed75 : q11EdgeS003G012082P00AtanSeries.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanSeries_exact : atser q11EdgeS003G012082P00AtanRatio = q11EdgeS003G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P00AtanRatio q11EdgeS003G012082P00AtanDown q11EdgeS003G012082P00AtanUp q11EdgeS003G012082P00AtanH0 q11EdgeS003G012082P00AtanP6 q11EdgeS003G012082P00AtanSeries
    q11EdgeS003G012082P00AtanDown_exact q11EdgeS003G012082P00AtanUp_exact q11EdgeS003G012082P00AtanH0_exact q11EdgeS003G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00AtanDown = N3.frac (131610273917) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P00AtanUp = N3.frac (65805136959) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P00AtanH0 = N3.frac (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ff02e1cd659df44
  have hBridge7 : q11EdgeS003G012082P00AtanP6 = N3.frac (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d71231134bc5a7bb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131610273917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131610273917 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (131610273917 : Int) * (8905126783815651554729559691740342137442536651359453833995998278951213658894151105800861897682568665901234275064266296922893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1172006175283591143549784267886748511148109510532729649519729180174629805126651030343639882008691289635422700609597010116653201958081881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) = N3.frac (1172006175283591143549784267886748511148109510532729649519729180174629805126651030343639882008691289635422700609597010116653201958081881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131610273917 : Int) * (27007072863531513754613332621739303877763173115117150222419446646074304156735778850258702834586364978972857517666005927862363222514161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) = N3.frac (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat)) = N3.frac (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1172006175283591143549784267886748511148109510532729649519729180174629805126651030343639882008691289635422700609597010116653201958081881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) - ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat))) = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1172006175283591143549784267886748511148109510532729649519729180174629805126651030343639882008691289635422700609597010116653201958081881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3554408257265760085206313828767341532317311498935658314317060847557406122803167555076883206373015836275953723208235706685311365990035550621438637 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18419290838637904218259570682923376531423457238056083753884135261544236282253661518282496271567024724912112427896925965908290068778732377365121109144410702038933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) + ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat))) = N3.frac (18419290838637904218259570682923376531423457238056083753884135261544236282253661518282496271567024724912112427896925965908290068778732377365121109144410702038933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65805136959 : Int) * 1099511627776 - (131610273917 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082P00AtanUp - q11EdgeS003G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18419290838637904218259570682923376531423457238056083753884135261544236282253661518282496271567024724912112427896925965908290068778732377365121109144410702038933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) + ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P00AtanUp - q11EdgeS003G012082P00AtanDown)) = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082P00AtanSeries.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d149fe2519f1cce5
  have hBridge52 : q11EdgeS003G012082P00AtanSeries.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f41ffd81455ed75
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) - ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat))) = q11EdgeS003G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanH0) + ((q11EdgeS003G012082P00AtanDown * q11EdgeS003G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P00AtanUp - q11EdgeS003G012082P00AtanDown)) = q11EdgeS003G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbc8edd949110412 : q11EdgeS003G012082P00AtanShifted.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32c29904bc017608 : q11EdgeS003G012082P00AtanShifted.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanShifted_exact : atanS q11EdgeS003G012082P00AtanReduced = q11EdgeS003G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P00AtanReduced q11EdgeS003G012082P00AtanRatio q11EdgeS003G012082P00AtanIndex q11EdgeS003G012082P00AtanSeries q11EdgeS003G012082P00AtanShifted
    q11EdgeS003G012082P00AtanIndex_exact q11EdgeS003G012082P00AtanRatio_exact q11EdgeS003G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00AtanSeries.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d149fe2519f1cce5
  have hBridge5 : q11EdgeS003G012082P00AtanSeries.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f41ffd81455ed75
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082P00AtanSeries.lo) = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082P00AtanSeries.hi) = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082P00AtanShifted.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbc8edd949110412
  have hBridge17 : q11EdgeS003G012082P00AtanShifted.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32c29904bc017608
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082P00AtanSeries.lo) = q11EdgeS003G012082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082P00AtanSeries.hi) = q11EdgeS003G012082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff1e6f0b8812bf09 : q11EdgeS003G012082P00AtanPositive.lo = N3.frac (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb792a181e0dd40a : q11EdgeS003G012082P00AtanPositive.hi = N3.frac (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P00AtanPositive_exact : atanP q11EdgeS003G012082P00AtanMagnitude = q11EdgeS003G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P00AtanMagnitude q11EdgeS003G012082P00AtanReduced q11EdgeS003G012082P00AtanShifted q11EdgeS003G012082P00AtanPositive
    q11EdgeS003G012082P00AtanReduced_exact q11EdgeS003G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00AtanMagnitude = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (10756696889619933195471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469132676269933195470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P00AtanShifted.lo = N3.frac (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbc8edd949110412
  have hBridge24 : q11EdgeS003G012082P00AtanShifted.hi = N3.frac (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32c29904bc017608
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18419290838778523381708554552985960578639490414298529357220478887034687007499986388257632613925343913324607423737820370020653830107057831429594649956032543016853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P00AtanShifted.hi) = N3.frac (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18419290838613272169036718965532896776590099561237124785196511149426019050580088693851470320410341924291947428151533606606456995331403169598810162778604132284523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P00AtanShifted.lo) = N3.frac (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P00AtanPositive.lo = N3.frac (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1e6f0b8812bf09
  have hBridge46 : q11EdgeS003G012082P00AtanPositive.hi = N3.frac (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb792a181e0dd40a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P00AtanShifted.hi) = q11EdgeS003G012082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P00AtanShifted.lo) = q11EdgeS003G012082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P00AtanValue_exact : atanI q11EdgeS003G012082P00AtanArgument = q11EdgeS003G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P00AtanArgument q11EdgeS003G012082P00AtanMagnitude q11EdgeS003G012082P00AtanPositive q11EdgeS003G012082P00AtanValue
    q11EdgeS003G012082P00AtanMagnitude_exact q11EdgeS003G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00AtanArgument = N3.frac (10756696889619933195471) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (10756696889619933195471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10756696889619933195471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P00AtanPositive.lo = N3.frac (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1e6f0b8812bf09
  have hBridge10 : q11EdgeS003G012082P00AtanPositive.hi = N3.frac (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb792a181e0dd40a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596121765901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2724798102094985542311269436985555562332560473280578429507555675130205766094492922042432754943047722960463532172961656221292920472384414326167831140692015040112748749737951232 rfl
  have hInt13 : (4280954503704899156698699969603346251394136028456045319870317717031402111876750770809165635838093316677099780487774423469969773639526035028579669916275956987097462309466311807 : Int) * 1099511627776 < ((1596121765901 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224199496558648668383613160886428513899412345999618639337941518387601171086478384451905271233359332216770281557557211750910905949803736275575839364576823359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P00AtanPositive.lo) = N3.frac (1596121765901) 1099511627776 := root129_rdn_cert (1596121765901 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596121765904 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 292372032571656329921043312292485238960126271635104715944280299041247569389288876457264905110138379687701582213476118270178418971534909211443212730738665145878453218101428223 rfl
  have hInt17 : (4280954503708051073459047290426148262666142829237256371157086096630898112878782701936784316320106456996968092238573122171572282482799728112466577246808917903305223935918437249 : Int) * 1099511627776 ≤ (1596121765904 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2656625566081977880773839285579498837271846547645092352901216894476559367791682430037073121066268675489532231517042749702025407450653241390300457774530173254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G012082P00AtanPositive.hi) = N3.frac (1596121765904) 1099511627776 := root129_rup_cert (1596121765904 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P00AtanValue.lo = N3.frac (1596121765901) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082P00AtanValue.hi = N3.frac (99757610369) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596121765901 : Int) * 1099511627776 = (1596121765901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P00AtanPositive.lo) = q11EdgeS003G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596121765904 : Int) * 68719476736 = (99757610369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P00AtanPositive.hi) = q11EdgeS003G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P00 : EV := ⟨⟨((-38308349729 : Rat) / 274877906944), ((-1197135929 : Rat) / 8589934592)⟩, ⟨((1672660070015 : Rat) / 2199023255552), ((1672660070017 : Rat) / 2199023255552)⟩, ⟨((1596121765901 : Rat) / 1099511627776), ((99757610369 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G012082P00AtU_exact : edge q11EdgeS003G012082P00U q11EdgeS003G012082Y = q11EdgeS003G012082P00 := by
  refine q11Edge082_exact q11EdgeS003G012082P00U q11EdgeS003G012082Y q11EdgeS003G012082P00LogArgument q11EdgeS003G012082P00AtanArgument q11EdgeS003G012082P00LogValue q11EdgeS003G012082P00AtanValue q11EdgeS003G012082P00
    q11EdgeS003G012082P00LogArgument_exact q11EdgeS003G012082P00AtanArgument_exact q11EdgeS003G012082P00LogValue_exact q11EdgeS003G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P00U = N3.frac (10756696889619933195471) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (10756696889619933195471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10756696889619933195471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P00LogValue.lo = N3.frac (1672660070015) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G012082P00LogValue.hi = N3.frac (1672660070017) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1672660070015 : Int) * (2199023255552 : Int) = (1672660070015 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) = N3.frac (1672660070015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1672660070017 : Int) * (2199023255552 : Int) = (1672660070017 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) = N3.frac (1672660070017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P00AtanValue.lo = N3.frac (1596121765901) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082P00AtanValue.hi = N3.frac (99757610369) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1672660070015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-526363185537 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-526363185537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10756696889619933195471 : Int) * (-526363185537 : Int) * (11134152080267661440636199895040000 : Int) = (-5661929240676287705981247261102927 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5661929240676287705981247261102927) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1596121765901 : Int) * (8698556312709110500497031168 : Int) = (3211108228004896748403671875 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.lo) = N3.frac (3211108228004896748403671875) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5661929240676287705981247261102927 : Int) * 8698556312709110500497031168 + (3211108228004896748403671875 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (-1551710708830019868024547261102927 : Int) * 11134152080267661440636199895040000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.lo)) = N3.frac (-1551710708830019868024547261102927) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1672660070017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-526363185535 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-526363185535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10756696889619933195471 : Int) * (-526363185535 : Int) * (2226830416053532288127239979008000 : Int) = (-1132385848130954862440401478942397 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1132385848130954862440401478942397) (2226830416053532288127239979008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543659769544319406281064448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (99757610369 : Int) * (543659769544319406281064448 : Int) = (200694264250683262853359375 : Int) * 1012645232573746529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.hi) = N3.frac (200694264250683262853359375) (543659769544319406281064448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543659769544319406281064448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2226830416053532288127239979008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1132385848130954862440401478942397 : Int) * 543659769544319406281064448 + (200694264250683262853359375 : Int) * 2226830416053532288127239979008000) * (2226830416053532288127239979008000 : Int) = (-310342141760156217793041478942397 : Int) * 2226830416053532288127239979008000 * 543659769544319406281064448 := rfl
  have hBridge77 : ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.hi)) = N3.frac (-310342141760156217793041478942397) (2226830416053532288127239979008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-153233398916 : Int) * 11134152080267661440636199895040000 ≤ (-1551710708830019868024547261102927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3919896001347418766259894928539648 rfl
  have hInt80 : (-1551710708830019868024547261102927 : Int) * 1099511627776 < ((-153233398916 : Int)+1) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7214256078920242674376304966500351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.lo))) = N3.frac (-153233398916) 1099511627776 := root129_rdn_cert (-153233398916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2226830416053532288127239979008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-153233398912 : Int)-1) * 2226830416053532288127239979008000 < (-310342141760156217793041478942397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533163463652406607173257609084927 rfl
  have hInt84 : (-310342141760156217793041478942397 : Int) * 1099511627776 ≤ (-153233398912 : Int) * 2226830416053532288127239979008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1693666952401125680953982369923072 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.hi))) = N3.frac (-153233398912) 1099511627776 := root129_rup_cert (-153233398912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P00.g.lo = N3.frac (-38308349729) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-153233398916 : Int) * 274877906944 = (-38308349729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.lo))) = q11EdgeS003G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P00.g.hi = N3.frac (-1197135929) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-153233398912 : Int) * 8589934592 = (-1197135929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P00AtanValue.hi))) = q11EdgeS003G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P00.l.lo = N3.frac (1672660070015) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1672660070015 : Int) * 2199023255552 = (1672660070015 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.lo) = q11EdgeS003G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P00.l.hi = N3.frac (1672660070017) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1672660070017 : Int) * 2199023255552 = (1672660070017 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P00LogValue.hi) = q11EdgeS003G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P00.a.lo = N3.frac (1596121765901) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596121765901 : Int) * 1099511627776 = (1596121765901 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082P00AtanValue.lo = q11EdgeS003G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P00.a.hi = N3.frac (99757610369) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99757610369 : Int) * 68719476736 = (99757610369 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G012082P00AtanValue.hi = q11EdgeS003G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P00_exact : edge (q11EdgeS003G012082X - pinnedEdge 0) q11EdgeS003G012082Y = q11EdgeS003G012082P00 := by
  rw [q11EdgeS003G012082P00U_exact]
  exact q11EdgeS003G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
