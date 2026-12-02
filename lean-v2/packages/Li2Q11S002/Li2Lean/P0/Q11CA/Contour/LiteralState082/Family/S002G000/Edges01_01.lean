/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G000.Coordinates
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
def q11EdgeS002G000082P01U : Rat := ((79273154373845219903 : Rat) / 39211791938603922500)
def q11EdgeS002G000082P01LogArgument : Rat := ((6314815108099527940010657193322427329409 : Rat) / 1537564627036363562677718332386006250000)
def q11EdgeS002G000082P01AtanArgument : Rat := ((79273154373845219903 : Rat) / 5530108834375000000)
theorem q11EdgeS002G000082P01U_exact : q11EdgeS002G000082X - pinnedEdge 1 = q11EdgeS002G000082P01U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (12 : Int) * 78423583877207845000) * (39211791938603922500 : Int) = (79273154373845219903 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 1) = N3.frac (79273154373845219903) (39211791938603922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P01U = N3.frac (79273154373845219903) (39211791938603922500) := rfl
  have hInt9 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79273154373845219903 : Int) * 39211791938603922500 = (79273154373845219903 : Int) * 39211791938603922500 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 1) = q11EdgeS002G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P01LogArgument_exact : q11EdgeS002G000082P01U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P01LogArgument := by
  have hBridge1 : q11EdgeS002G000082P01U = N3.frac (79273154373845219903) (39211791938603922500) := rfl
  have hInt2 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79273154373845219903 : Int) * (79273154373845219903 : Int) * (1537564627036363562677718332386006250000 : Int) = (6284233004379495518829016568322427329409 : Int) * 39211791938603922500 * 39211791938603922500 := rfl
  have hBridge6 : (q11EdgeS002G000082P01U * q11EdgeS002G000082P01U) = N3.frac (6284233004379495518829016568322427329409) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01U ^ 2) = (q11EdgeS002G000082P01U * q11EdgeS002G000082P01U) := pow_two q11EdgeS002G000082P01U
  have hBridge8 : (q11EdgeS002G000082P01U ^ 2) = N3.frac (6284233004379495518829016568322427329409) (1537564627036363562677718332386006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6284233004379495518829016568322427329409 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 1537564627036363562677718332386006250000) * (1537564627036363562677718332386006250000 : Int) = (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P01U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P01LogArgument = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := rfl
  have hInt23 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 = (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P01U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P01AtanArgument_exact : q11EdgeS002G000082P01U / q11EdgeS002G000082Y = q11EdgeS002G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P01U = N3.frac (79273154373845219903) (39211791938603922500) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79273154373845219903 : Int) * 15684716775441569 * (5530108834375000000 : Int) = (79273154373845219903 : Int) * 39211791938603922500 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P01U / q11EdgeS002G000082Y) = N3.frac (79273154373845219903) (5530108834375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P01AtanArgument = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hInt10 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79273154373845219903 : Int) * 5530108834375000000 = (79273154373845219903 : Int) * 5530108834375000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P01U / q11EdgeS002G000082Y) = q11EdgeS002G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P01LogK : Int := 2
def q11EdgeS002G000082P01LogDown : Rat := ((1128930211537 : Rat) / 1099511627776)
def q11EdgeS002G000082P01LogUp : Rat := ((564465105769 : Rat) / 549755813888)
def q11EdgeS002G000082P01LogY : Rat := ((29418583761 : Rat) / 2228441839313)
theorem q11EdgeS002G000082P01LogK_exact : logRed q11EdgeS002G000082P01LogArgument = q11EdgeS002G000082P01LogK := by
  have hBridge1 : q11EdgeS002G000082P01LogArgument = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := rfl
  have hInt2 : (1537564627036363562677718332386006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (609227436973171055495168561027818391489 : Int) * 6314815108099527940010657193322427329409 + (-2502111817362944461008188828125489500852 : Int) * 1537564627036363562677718332386006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P01LogArgument.num = (6314815108099527940010657193322427329409 : Int) ∧ q11EdgeS002G000082P01LogArgument.den = (1537564627036363562677718332386006250000 : Nat) := N3.canonical hInt2 (609227436973171055495168561027818391489) (-2502111817362944461008188828125489500852) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6314815108099527940010657193322427329409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6314815108099527940010657193322427329409 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6314815108099527940010657193322427329409 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1537564627036363562677718332386006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1537564627036363562677718332386006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1537564627036363562677718332386006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6314815108099527940010657193322427329409 : Int) * 1 * (6150258508145454250710873329544025000000 : Int) = (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P01LogArgument / pow2z (2 : Int)) = N3.frac (6314815108099527940010657193322427329409) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6314815108099527940010657193322427329409 : Int) * 3 ≤ (4 : Int) * 6150258508145454250710873329544025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5656588708283233182811521738208818011773 rfl
  have hBridge42 : (q11EdgeS002G000082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt45 : (2 : Int) * 6150258508145454250710873329544025000000 ≤ (6314815108099527940010657193322427329409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6643928308007675318610224920879231988227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6314815108099527940010657193322427329409 : Int) - (Nat.log2 1537564627036363562677718332386006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G000082P01LogDown_exact : rdn (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK) = q11EdgeS002G000082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogArgument = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := rfl
  have hInt10 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6314815108099527940010657193322427329409 : Int) * 1 * (6150258508145454250710873329544025000000 : Int) = (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK) = N3.frac (6314815108099527940010657193322427329409) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6150258508145454250710873329544025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128930211537 : Int) * 6150258508145454250710873329544025000000 ≤ (6314815108099527940010657193322427329409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3107662318327708869317935561541721064384 rfl
  have hInt18 : (6314815108099527940010657193322427329409 : Int) * 1099511627776 < ((1128930211537 : Int)+1) * 6150258508145454250710873329544025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3042596189817745381392937768002303935615 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK)) = N3.frac (1128930211537) 1099511627776 := root129_rdn_cert (1128930211537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P01LogDown = N3.frac (1128930211537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128930211537 : Int) * 1099511627776 = (1128930211537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK)) = q11EdgeS002G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P01LogUp_exact : rup (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK) = q11EdgeS002G000082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogArgument = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := rfl
  have hInt10 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6314815108099527940010657193322427329409 : Int) * 1 * (6150258508145454250710873329544025000000 : Int) = (6314815108099527940010657193322427329409 : Int) * 1537564627036363562677718332386006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK) = N3.frac (6314815108099527940010657193322427329409) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6150258508145454250710873329544025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128930211538 : Int)-1) * 6150258508145454250710873329544025000000 < (6314815108099527940010657193322427329409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3107662318327708869317935561541721064383 rfl
  have hInt18 : (6314815108099527940010657193322427329409 : Int) * 1099511627776 ≤ (1128930211538 : Int) * 6150258508145454250710873329544025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3042596189817745381392937768002303935616 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK)) = N3.frac (1128930211538) 1099511627776 := root129_rup_cert (1128930211538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P01LogUp = N3.frac (564465105769) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128930211538 : Int) * 549755813888 = (564465105769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P01LogArgument / pow2z q11EdgeS002G000082P01LogK)) = q11EdgeS002G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P01LogY_exact : logCoordinate q11EdgeS002G000082P01LogDown = q11EdgeS002G000082P01LogY := by
  have hBridge1 : q11EdgeS002G000082P01LogDown = N3.frac (1128930211537) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128930211537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29418583761 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P01LogDown - (1 : Rat)) = N3.frac (29418583761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128930211537 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228441839313 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P01LogDown + (1 : Rat)) = N3.frac (2228441839313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29418583761 : Int) * 1099511627776 * (2228441839313 : Int) = (29418583761 : Int) * 1099511627776 * (2228441839313 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P01LogDown - (1 : Rat)) / (q11EdgeS002G000082P01LogDown + (1 : Rat))) = N3.frac (29418583761) (2228441839313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P01LogDown = ((q11EdgeS002G000082P01LogDown - (1 : Rat)) / (q11EdgeS002G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P01LogDown = N3.frac (29418583761) (2228441839313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt23 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29418583761 : Int) * 2228441839313 = (29418583761 : Int) * 2228441839313 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P01LogDown = q11EdgeS002G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P01LogH0 : Rat := ((166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764 : Rat) / 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695)
def q11EdgeS002G000082P01LogH1 : Rat := ((33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167 : Rat) / 100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965)
def q11EdgeS002G000082P01LogH2 : Rat := ((1347269799092920088909395965892104675770224061036480714516482560790699838624 : Rat) / 6735510419781350398059639211348344599609228306288846893046867772130190641495)
def q11EdgeS002G000082P01LogH3 : Rat := ((271304359892737193003578726107565046952580952996855 : Rat) / 1898873092123044359426289235076219467411181710585997)
def q11EdgeS002G000082P01LogH4 : Rat := ((54633272420842298391577748 : Rat) / 491629350088869944718884931)
def q11EdgeS002G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P01LogP1 : Rat := ((865453070502972905121 : Rat) / 4965953031200706512311969)
def q11EdgeS002G000082P01LogP2 : Rat := ((749009017243023789980558086225858468024641 : Rat) / 24660689508091485187354405650340512563781580656961)
def q11EdgeS002G000082P01LogP3 : Rat := ((648232153807389116486258093754530997275330437312402169983086561 : Rat) / 122463825814206370873811622024515356356531423750706307146306686766003466209)
def q11EdgeS002G000082P01LogP4 : Rat := ((561014507911360309140965085047377387092412404192879292646778407172689781020583178881 : Rat) / 608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521)
def q11EdgeS002G000082P01LogP5 : Rat := ((485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601 : Rat) / 3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849)
def q11EdgeS002G000082P01LogP6 : Rat := ((420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721 : Rat) / 14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681)
theorem q11EdgeS002G000082P01LogH6_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 6 0 = q11EdgeS002G000082P01LogH6 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P01LogH5_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 5 1 = q11EdgeS002G000082P01LogH5 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4965953031200706512311969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH6)) = q11EdgeS002G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 5 0 q11EdgeS002G000082P01LogH6 q11EdgeS002G000082P01LogH5 q11EdgeS002G000082P01LogH6_exact hBridge32
theorem q11EdgeS002G000082P01LogH4_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 4 2 = q11EdgeS002G000082P01LogH4 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH4 = N3.frac (54633272420842298391577748) (491629350088869944718884931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54625483343207771635431659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (1 : Int) * (54625483343207771635431659 : Int) = (865453070502972905121 : Int) * 4965953031200706512311969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH5) = N3.frac (865453070502972905121) (54625483343207771635431659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54625483343207771635431659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491629350088869944718884931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54625483343207771635431659 + (865453070502972905121 : Int) * 9) * (491629350088869944718884931 : Int) = (54633272420842298391577748 : Int) * 9 * 54625483343207771635431659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH5)) = N3.frac (54633272420842298391577748) (491629350088869944718884931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491629350088869944718884931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491629350088869944718884931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54633272420842298391577748 : Int) * 491629350088869944718884931 = (54633272420842298391577748 : Int) * 491629350088869944718884931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH5)) = q11EdgeS002G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 4 1 q11EdgeS002G000082P01LogH5 q11EdgeS002G000082P01LogH4 q11EdgeS002G000082P01LogH5_exact hBridge32
theorem q11EdgeS002G000082P01LogH3_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 3 3 = q11EdgeS002G000082P01LogH3 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH3 = N3.frac (271304359892737193003578726107565046952580952996855) (1898873092123044359426289235076219467411181710585997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH4 = N3.frac (54633272420842298391577748) (491629350088869944718884931) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491629350088869944718884931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271267584589006337060898462153745638201597387226571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (54633272420842298391577748 : Int) * (271267584589006337060898462153745638201597387226571 : Int) = (5253614818693706097180564831344107283366538612 : Int) * 4965953031200706512311969 * 491629350088869944718884931 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH4) = N3.frac (5253614818693706097180564831344107283366538612) (271267584589006337060898462153745638201597387226571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271267584589006337060898462153745638201597387226571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1898873092123044359426289235076219467411181710585997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271267584589006337060898462153745638201597387226571 + (5253614818693706097180564831344107283366538612 : Int) * 7) * (1898873092123044359426289235076219467411181710585997 : Int) = (271304359892737193003578726107565046952580952996855 : Int) * 7 * 271267584589006337060898462153745638201597387226571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH4)) = N3.frac (271304359892737193003578726107565046952580952996855) (1898873092123044359426289235076219467411181710585997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1898873092123044359426289235076219467411181710585997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1898873092123044359426289235076219467411181710585997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271304359892737193003578726107565046952580952996855 : Int) * 1898873092123044359426289235076219467411181710585997 = (271304359892737193003578726107565046952580952996855 : Int) * 1898873092123044359426289235076219467411181710585997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH4)) = q11EdgeS002G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 3 2 q11EdgeS002G000082P01LogH4 q11EdgeS002G000082P01LogH3 q11EdgeS002G000082P01LogH4_exact hBridge32
theorem q11EdgeS002G000082P01LogH2_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 2 4 = q11EdgeS002G000082P01LogH2 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH2 = N3.frac (1347269799092920088909395965892104675770224061036480714516482560790699838624) (6735510419781350398059639211348344599609228306288846893046867772130190641495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH3 = N3.frac (271304359892737193003578726107565046952580952996855) (1898873092123044359426289235076219467411181710585997) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1898873092123044359426289235076219467411181710585997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1347102083956270079611927842269668919921845661257769378609373554426038128299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (271304359892737193003578726107565046952580952996855 : Int) * (1347102083956270079611927842269668919921845661257769378609373554426038128299 : Int) = (33543027330001859493624724487151169675679955742267181421801272932342065 : Int) * 4965953031200706512311969 * 1898873092123044359426289235076219467411181710585997 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH3) = N3.frac (33543027330001859493624724487151169675679955742267181421801272932342065) (1347102083956270079611927842269668919921845661257769378609373554426038128299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1347102083956270079611927842269668919921845661257769378609373554426038128299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6735510419781350398059639211348344599609228306288846893046867772130190641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1347102083956270079611927842269668919921845661257769378609373554426038128299 + (33543027330001859493624724487151169675679955742267181421801272932342065 : Int) * 5) * (6735510419781350398059639211348344599609228306288846893046867772130190641495 : Int) = (1347269799092920088909395965892104675770224061036480714516482560790699838624 : Int) * 5 * 1347102083956270079611927842269668919921845661257769378609373554426038128299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH3)) = N3.frac (1347269799092920088909395965892104675770224061036480714516482560790699838624) (6735510419781350398059639211348344599609228306288846893046867772130190641495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6735510419781350398059639211348344599609228306288846893046867772130190641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6735510419781350398059639211348344599609228306288846893046867772130190641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1347269799092920088909395965892104675770224061036480714516482560790699838624 : Int) * 6735510419781350398059639211348344599609228306288846893046867772130190641495 = (1347269799092920088909395965892104675770224061036480714516482560790699838624 : Int) * 6735510419781350398059639211348344599609228306288846893046867772130190641495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH3)) = q11EdgeS002G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 2 3 q11EdgeS002G000082P01LogH3 q11EdgeS002G000082P01LogH2 q11EdgeS002G000082P01LogH3_exact hBridge32
theorem q11EdgeS002G000082P01LogH1_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 1 5 = q11EdgeS002G000082P01LogH1 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH1 = N3.frac (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167) (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH2 = N3.frac (1347269799092920088909395965892104675770224061036480714516482560790699838624) (6735510419781350398059639211348344599609228306288846893046867772130190641495) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6735510419781350398059639211348344599609228306288846893046867772130190641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (1347269799092920088909395965892104675770224061036480714516482560790699838624 : Int) * (33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655 : Int) = (1165998784420891111042861718268797781924764745421066990622696525180017873224877160351419163193504 : Int) * 4965953031200706512311969 * 6735510419781350398059639211348344599609228306288846893046867772130190641495 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH2) = N3.frac (1165998784420891111042861718268797781924764745421066990622696525180017873224877160351419163193504) (33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655 + (1165998784420891111042861718268797781924764745421066990622696525180017873224877160351419163193504 : Int) * 3) * (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 : Int) = (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167 : Int) * 3 * 33448228385797140171512562951554891317682353369872832082783419307956236702186329286898187359676553655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH2)) = N3.frac (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167) (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167 : Int) * 100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 = (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167 : Int) * 100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH2)) = q11EdgeS002G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 1 4 q11EdgeS002G000082P01LogH2 q11EdgeS002G000082P01LogH1 q11EdgeS002G000082P01LogH2_exact hBridge32
theorem q11EdgeS002G000082P01LogH0_exact : hsum (q11EdgeS002G000082P01LogY ^ 2) 0 6 = q11EdgeS002G000082P01LogH0 := by
  have hBridge1 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt2 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge6 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge8 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P01LogH0 = N3.frac (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764) (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P01LogH1 = N3.frac (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167) (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965) := rfl
  have hInt19 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (865453070502972905121 : Int) * (33451726382150402844845691536709697711028127664109095283755287397531776755806003918379241617166134167 : Int) * (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) = (9650299770352457114517141524916975358653461806194895553070251315358527785549261258457970158856437345622959765090949123069 : Int) * 4965953031200706512311969 * 100344685157391420514537688854664673953047060109618496248350257923868710106558987860694562079029660965 := rfl
  have hBridge23 : ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH1) = N3.frac (9650299770352457114517141524916975358653461806194895553070251315358527785549261258457970158856437345622959765090949123069) (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 + (9650299770352457114517141524916975358653461806194895553070251315358527785549261258457970158856437345622959765090949123069 : Int) * 1) * (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) = (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764 : Int) * 1 * 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH1)) = N3.frac (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764) (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764 : Int) * 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 = (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764 : Int) * 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P01LogY ^ 2) * q11EdgeS002G000082P01LogH1)) = q11EdgeS002G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 0 5 q11EdgeS002G000082P01LogH1 q11EdgeS002G000082P01LogH0 q11EdgeS002G000082P01LogH1_exact hBridge32
theorem q11EdgeS002G000082P01LogP0_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P01LogP0 := by
  have hBridge1 : q11EdgeS002G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P01LogP1_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P01LogP1 := by
  have hBridge1 : q11EdgeS002G000082P01LogP1 = N3.frac (865453070502972905121) (4965953031200706512311969) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (865453070502972905121 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 1 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP0 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (865453070502972905121 : Int) * 4965953031200706512311969 = (865453070502972905121 : Int) * 4965953031200706512311969 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP0 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 0 q11EdgeS002G000082P01LogP0 q11EdgeS002G000082P01LogP1 q11EdgeS002G000082P01LogP0_exact hBridge19
theorem q11EdgeS002G000082P01LogP2_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P01LogP2 := by
  have hBridge1 : q11EdgeS002G000082P01LogP2 = N3.frac (749009017243023789980558086225858468024641) (24660689508091485187354405650340512563781580656961) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP1 = N3.frac (865453070502972905121) (4965953031200706512311969) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24660689508091485187354405650340512563781580656961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (865453070502972905121 : Int) * (865453070502972905121 : Int) * (24660689508091485187354405650340512563781580656961 : Int) = (749009017243023789980558086225858468024641 : Int) * 4965953031200706512311969 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP1 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (749009017243023789980558086225858468024641) (24660689508091485187354405650340512563781580656961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24660689508091485187354405650340512563781580656961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24660689508091485187354405650340512563781580656961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749009017243023789980558086225858468024641 : Int) * 24660689508091485187354405650340512563781580656961 = (749009017243023789980558086225858468024641 : Int) * 24660689508091485187354405650340512563781580656961 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP1 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 1 q11EdgeS002G000082P01LogP1 q11EdgeS002G000082P01LogP2 q11EdgeS002G000082P01LogP1_exact hBridge19
theorem q11EdgeS002G000082P01LogP3_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P01LogP3 := by
  have hBridge1 : q11EdgeS002G000082P01LogP3 = N3.frac (648232153807389116486258093754530997275330437312402169983086561) (122463825814206370873811622024515356356531423750706307146306686766003466209) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP2 = N3.frac (749009017243023789980558086225858468024641) (24660689508091485187354405650340512563781580656961) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (24660689508091485187354405650340512563781580656961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122463825814206370873811622024515356356531423750706307146306686766003466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (749009017243023789980558086225858468024641 : Int) * (865453070502972905121 : Int) * (122463825814206370873811622024515356356531423750706307146306686766003466209 : Int) = (648232153807389116486258093754530997275330437312402169983086561 : Int) * 24660689508091485187354405650340512563781580656961 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP2 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (648232153807389116486258093754530997275330437312402169983086561) (122463825814206370873811622024515356356531423750706307146306686766003466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122463825814206370873811622024515356356531423750706307146306686766003466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122463825814206370873811622024515356356531423750706307146306686766003466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (648232153807389116486258093754530997275330437312402169983086561 : Int) * 122463825814206370873811622024515356356531423750706307146306686766003466209 = (648232153807389116486258093754530997275330437312402169983086561 : Int) * 122463825814206370873811622024515356356531423750706307146306686766003466209 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP2 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 2 q11EdgeS002G000082P01LogP2 q11EdgeS002G000082P01LogP3 q11EdgeS002G000082P01LogP2_exact hBridge19
theorem q11EdgeS002G000082P01LogP4_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P01LogP4 := by
  have hBridge1 : q11EdgeS002G000082P01LogP4 = N3.frac (561014507911360309140965085047377387092412404192879292646778407172689781020583178881) (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP3 = N3.frac (648232153807389116486258093754530997275330437312402169983086561) (122463825814206370873811622024515356356531423750706307146306686766003466209) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (122463825814206370873811622024515356356531423750706307146306686766003466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648232153807389116486258093754530997275330437312402169983086561 : Int) * (865453070502972905121 : Int) * (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 : Int) = (561014507911360309140965085047377387092412404192879292646778407172689781020583178881 : Int) * 122463825814206370873811622024515356356531423750706307146306686766003466209 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP3 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (561014507911360309140965085047377387092412404192879292646778407172689781020583178881) (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (561014507911360309140965085047377387092412404192879292646778407172689781020583178881 : Int) * 608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 = (561014507911360309140965085047377387092412404192879292646778407172689781020583178881 : Int) * 608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP3 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 3 q11EdgeS002G000082P01LogP3 q11EdgeS002G000082P01LogP4 q11EdgeS002G000082P01LogP3_exact hBridge19
theorem q11EdgeS002G000082P01LogP5_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P01LogP5 := by
  have hBridge1 : q11EdgeS002G000082P01LogP5 = N3.frac (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601) (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP4 = N3.frac (561014507911360309140965085047377387092412404192879292646778407172689781020583178881) (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561014507911360309140965085047377387092412404192879292646778407172689781020583178881 : Int) * (865453070502972905121 : Int) * (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 : Int) = (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601 : Int) * 608149607014493457663864780937361660321497333997687856050607623781022485494296896125421588357755521 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP4 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601) (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601 : Int) * 3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 = (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601 : Int) * 3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP4 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 4 q11EdgeS002G000082P01LogP4 q11EdgeS002G000082P01LogP5 q11EdgeS002G000082P01LogP4_exact hBridge19
theorem q11EdgeS002G000082P01LogP6_exact : (q11EdgeS002G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P01LogP6 := by
  have hBridge1 : q11EdgeS002G000082P01LogP6 = N3.frac (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721) (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681) := rfl
  have hBridge2 : q11EdgeS002G000082P01LogP5 = N3.frac (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601) (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849) := rfl
  have hBridge3 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hInt4 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge8 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge10 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge9.trans hBridge8
  have hInt11 : (3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485531728468601164281402428264667715843614931222721090193691377141548059899072248444552664449401783949601 : Int) * (865453070502972905121 : Int) * (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 : Int) = (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721 : Int) * 3020042384377142233603313028155280636332252301394141664079218766149676526533506489168402222548960331783070717267033384130849 * 4965953031200706512311969 := rfl
  have hBridge15 : (q11EdgeS002G000082P01LogP5 * (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721) (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721 : Int) * 14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 = (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721 : Int) * 14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 := rfl
  have hBridge19 : (q11EdgeS002G000082P01LogP5 * (q11EdgeS002G000082P01LogY ^ 2)) = q11EdgeS002G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01LogY ^ 2) 5 q11EdgeS002G000082P01LogP5 q11EdgeS002G000082P01LogP6 q11EdgeS002G000082P01LogP5_exact hBridge19
def q11EdgeS002G000082P01LogPositive : QI := ⟨((1553278673035 : Rat) / 1099511627776), ((1553278673037 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P01LogPositive_exact : logPos q11EdgeS002G000082P01LogArgument q11EdgeS002G000082P01LogK = q11EdgeS002G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P01LogArgument q11EdgeS002G000082P01LogK q11EdgeS002G000082P01LogDown q11EdgeS002G000082P01LogUp q11EdgeS002G000082P01LogY q11EdgeS002G000082P01LogH0 q11EdgeS002G000082P01LogP6 q11EdgeS002G000082P01LogPositive
    q11EdgeS002G000082P01LogDown_exact q11EdgeS002G000082P01LogUp_exact q11EdgeS002G000082P01LogY_exact q11EdgeS002G000082P01LogH0_exact q11EdgeS002G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01LogDown = N3.frac (1128930211537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P01LogUp = N3.frac (564465105769) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P01LogY = N3.frac (29418583761) (2228441839313) := rfl
  have hBridge7 : q11EdgeS002G000082P01LogH0 = N3.frac (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764) (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695) := rfl
  have hBridge8 : q11EdgeS002G000082P01LogP6 = N3.frac (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721) (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128930211537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128930211536 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228441839313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228441839312 rfl
  have hInt15 : (0 : Int) * 2228441839313 ≤ (29418583761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29418583761 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G000082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29418583761 : Int) * (166111981440513175305296733690065351973632530038483986419910102389547567487128406165520580210351674685414512409451927076319764 : Int) * (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) = (4886779239713414286542948707020898170600255248371489707951311865236991365013887306142796019087549740999490158322435444797576816853752404 : Int) * 2228441839313 * 166102331140742822848182216548540434998273876576677791524357032138232208959342856904262122240192818248068889449686836127196695 := rfl
  have hBridge21 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0) = N3.frac (4886779239713414286542948707020898170600255248371489707951311865236991365013887306142796019087549740999490158322435444797576816853752404) (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4886779239713414286542948707020898170600255248371489707951311865236991365013887306142796019087549740999490158322435444797576816853752404 : Int) * (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) = (9773558479426828573085897414041796341200510496742979415902623730473982730027774612285592038175099481998980316644870889595153633707504808 : Int) * 1 * 370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) = N3.frac (9773558479426828573085897414041796341200510496742979415902623730473982730027774612285592038175099481998980316644870889595153633707504808) (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33420808310330898762785401165578590318346869739738955360953258731740016198423899343026332169434726288693469576699298712649019675055510523945681610260908413675153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29418583761 : Int) * (420204925229766580229186943476811404903127905842145142537421732397117809539967648086818519077240760708055623908760804418806721 : Int) * (33420808310330898762785401165578590318346869739738955360953258731740016198423899343026332169434726288693469576699298712649019675055510523945681610260908413675153 : Int) = (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 2228441839313 * 14997388633052278696083141496655667049649953172144924899730307584717911017648593517769759661370633382137132513284487940360814123864856992202604831681 := rfl
  have hBridge31 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) = N3.frac (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681) (33420808310330898762785401165578590318346869739738955360953258731740016198423899343026332169434726288693469576699298712649019675055510523945681610260908413675153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228441839313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29418583761 : Int) * (29418583761 : Int) * (4965953031200706512311969 : Int) = (865453070502972905121 : Int) * 2228441839313 * 2228441839313 := rfl
  have hBridge36 : (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) = N3.frac (865453070502972905121) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G000082P01LogY ^ 2) = (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogY) := pow_two q11EdgeS002G000082P01LogY
  have hBridge38 : (q11EdgeS002G000082P01LogY ^ 2) = N3.frac (865453070502972905121) (4965953031200706512311969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4965953031200706512311969 - (865453070502972905121 : Int) * 1) * (4965953031200706512311969 : Int) = (4965087578130203539406848 : Int) * 1 * 4965953031200706512311969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2)) = N3.frac (4965087578130203539406848) (4965953031200706512311969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33420808310330898762785401165578590318346869739738955360953258731740016198423899343026332169434726288693469576699298712649019675055510523945681610260908413675153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4965953031200706512311969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33414983820854429903060370232721998840879447593249335227869204175220094815176718317983390780019542621817816322804585446726474216025314295189006266637322316414976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4965087578130203539406848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 4965953031200706512311969 * (33414983820854429903060370232721998840879447593249335227869204175220094815176718317983390780019542621817816322804585446726474216025314295189006266637322316414976 : Int) = (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 33420808310330898762785401165578590318346869739738955360953258731740016198423899343026332169434726288693469576699298712649019675055510523945681610260908413675153 * (4965087578130203539406848 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))) = N3.frac (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681) (33414983820854429903060370232721998840879447593249335227869204175220094815176718317983390780019542621817816322804585446726474216025314295189006266637322316414976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33414983820854429903060370232721998840879447593249335227869204175220094815176718317983390780019542621817816322804585446726474216025314295189006266637322316414976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * (16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 : Int) = (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 1 * 33414983820854429903060370232721998840879447593249335227869204175220094815176718317983390780019542621817816322804585446726474216025314295189006266637322316414976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2)))) = N3.frac (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681) (16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G000082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G000082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G000082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564465105769 : Int) * 1099511627776 - (1128930211537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128930211537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128930211537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128930211537 : Int) = (1 : Int) * 1099511627776 * (1128930211537 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) / q11EdgeS002G000082P01LogDown) = N3.frac (1) (1128930211537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9773558479426828573085897414041796341200510496742979415902623730473982730027774612285592038175099481998980316644870889595153633707504808 : Int) * 16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 - (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535) * (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) = (24263286900165633507392039533862166951384170524196357636669372113367586690024257237014535134271861116191294718000184610400644416744029575144697490969375759890137 : Int) * 370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 * 16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) = N3.frac (24263286900165633507392039533862166951384170524196357636669372113367586690024257237014535134271861116191294718000184610400644416744029575144697490969375759890137) (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24263286900165633507392039533862166951384170524196357636669372113367586690024257237014535134271861116191294718000184610400644416744029575144697490969375759890137 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) * (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Int) = (123800839158405747775787485128516503521488821719327929839661797645158040529104069241416453514110974632312244845436214582853096638901908861078165821219844310403862428800226239881 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogK : Rat) * L2.lo)) = N3.frac (123800839158405747775787485128516503521488821719327929839661797645158040529104069241416453514110974632312244845436214582853096638901908861078165821219844310403862428800226239881) (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9773558479426828573085897414041796341200510496742979415902623730473982730027774612285592038175099481998980316644870889595153633707504808 : Int) * 16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 + (12361833789656630310950862673600148876342754388913668119656425311506337594936383132472242003479783747653292039406993946508404445408257681 : Int) * 370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535) * (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) = (24263286900165633507393399335579029180718375119090453653045769816350367193517419443798800831407304118335866664620567386612886278868364344478813415458370668235047 : Int) * 370149384321453933620906900004006713513106555498650605623496946737828037001656953675522044834012127872499746315593393471133820628334670535 * 16707491910427214951530185116360999420439723796624667613934602087610047407588359158991695390009771310908908161402292723363237108012657147594503133318661158207488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) = N3.frac (24263286900165633507393399335579029180718375119090453653045769816350367193517419443798800831407304118335866664620567386612886278868364344478813415458370668235047) (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128930211537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24263286900165633507393399335579029180718375119090453653045769816350367193517419443798800831407304118335866664620567386612886278868364344478813415458370668235047 : Int) * 1128930211537 + (1 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) * (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) = (24263286900979600611544531391168072379375886084084109421739485437871525888119569999955726022497149457619900117512602698328096580201960340453585936874439697795367 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 * 1128930211537 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) / q11EdgeS002G000082P01LogDown)) = N3.frac (24263286900979600611544531391168072379375886084084109421739485437871525888119569999955726022497149457619900117512602698328096580201960340453585936874439697795367) (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24263286900979600611544531391168072379375886084084109421739485437871525888119569999955726022497149457619900117512602698328096580201960340453585936874439697795367 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840) * (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Int) = (123800839158483373728125733950485812286200205150065183192906434461386206406983032615800217409437589760726178779878114162104141108850885660554679161958756532707312569244509985399 : Int) * 918912055073496822334160181399854968124184808814356718766403114818552607417359753744543246450537422099989948877126099784978040940696143117697672332526363701411840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) / q11EdgeS002G000082P01LogDown)) + ((q11EdgeS002G000082P01LogK : Rat) * L2.hi)) = N3.frac (123800839158483373728125733950485812286200205150065183192906434461386206406983032615800217409437589760726178779878114162104141108850885660554679161958756532707312569244509985399) (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553278673035 : Int) * 87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 ≤ (123800839158405747775787485128516503521488821719327929839661797645158040529104069241416453514110974632312244845436214582853096638901908861078165821219844310403862428800226239881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54183462330939641868668112528610125844333305230238280690173419321166560699835264584469596353427430131887503926000578473850239790501139295185754110532465607705655728626158534656 rfl
  have hInt114 : (123800839158405747775787485128516503521488821719327929839661797645158040529104069241416453514110974632312244845436214582853096638901908861078165821219844310403862428800226239881 : Int) * 1099511627776 < ((1553278673035 : Int)+1) * 87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33450820265028301545463069321809392447539177910168968642865207809203828038545144059686215571558209640526698657038333325101676040177432703190870219275422776294344271373841465343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogK : Rat) * L2.lo))) = N3.frac (1553278673035) 1099511627776 := root129_rdn_cert (1553278673035 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553278673037 : Int)-1) * 87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 < (123800839158483373728125733950485812286200205150065183192906434461386206406983032615800217409437589760726178779878114162104141108850885660554679161958756532707312569244509985399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51899816948061854043326040479547590319253608279155988310103629196435222037632797396538863447113559737410377822807086776660920417902495253630241949172613364455888597540482842623 rfl
  have hInt118 : (123800839158483373728125733950485812286200205150065183192906434461386206406983032615800217409437589760726178779878114162104141108850885660554679161958756532707312569244509985399 : Int) * 1099511627776 ≤ (1553278673037 : Int) * 87634282595967943414131181850419518291872483140407249333038627130370388738380408644155811924985639772414202583038911798951915830678571998376624329807888384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35734465647906089370805141370871927972618874861251261022934997933935166700747611247616948477872080035003824760231825022290995412776076744746382380635275019544111402459517157376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) / q11EdgeS002G000082P01LogDown)) + ((q11EdgeS002G000082P01LogK : Rat) * L2.hi))) = N3.frac (1553278673037) 1099511627776 := root129_rup_cert (1553278673037 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G000082P01LogPositive.lo = N3.frac (1553278673035) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G000082P01LogPositive.hi = N3.frac (1553278673037) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553278673035 : Int) * 1099511627776 = (1553278673035 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogK : Rat) * L2.lo))) = q11EdgeS002G000082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553278673037 : Int) * 1099511627776 = (1553278673037 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P01LogY * q11EdgeS002G000082P01LogP6) / ((1 : Rat) - (q11EdgeS002G000082P01LogY ^ 2))))) + ((q11EdgeS002G000082P01LogUp - q11EdgeS002G000082P01LogDown) / q11EdgeS002G000082P01LogDown)) + ((q11EdgeS002G000082P01LogK : Rat) * L2.hi))) = q11EdgeS002G000082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G000082P01LogValue : QI := ⟨((1553278673035 : Rat) / 1099511627776), ((1553278673037 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P01LogValue_exact : logI q11EdgeS002G000082P01LogArgument = q11EdgeS002G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P01LogArgument q11EdgeS002G000082P01LogK q11EdgeS002G000082P01LogPositive q11EdgeS002G000082P01LogValue q11EdgeS002G000082P01LogK_exact q11EdgeS002G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01LogArgument = N3.frac (6314815108099527940010657193322427329409) (1537564627036363562677718332386006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1537564627036363562677718332386006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537564627036363562677718332386006249999 rfl
  have hInt7 : (0 : Int) * 1537564627036363562677718332386006250000 < (6314815108099527940010657193322427329409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6314815108099527940010657193322427329408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P01LogPositive.lo = N3.frac (1553278673035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P01LogPositive.hi = N3.frac (1553278673037) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P01LogValue.lo = N3.frac (1553278673035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P01LogValue.hi = N3.frac (1553278673037) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553278673035 : Int) * 1099511627776 = (1553278673035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P01LogPositive.lo = q11EdgeS002G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553278673037 : Int) * 1099511627776 = (1553278673037 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P01LogPositive.hi = q11EdgeS002G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P01AtanMagnitude : Rat := ((79273154373845219903 : Rat) / 5530108834375000000)
def q11EdgeS002G000082P01AtanReduced : Rat := ((5530108834375000000 : Rat) / 79273154373845219903)
def q11EdgeS002G000082P01AtanRatio : Rat := ((5530108834375000000 : Rat) / 79273154373845219903)
def q11EdgeS002G000082P01AtanDown : Rat := ((76702119579 : Rat) / 1099511627776)
def q11EdgeS002G000082P01AtanUp : Rat := ((19175529895 : Rat) / 274877906944)
def q11EdgeS002G000082P01AtanIndex : Nat := 0
theorem q11EdgeS002G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P01AtanArgument = q11EdgeS002G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P01AtanArgument = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt5 : (0 : Int) * 5530108834375000000 ≤ (79273154373845219903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79273154373845219903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P01AtanMagnitude = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hInt8 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79273154373845219903 : Int) * 5530108834375000000 = (79273154373845219903 : Int) * 5530108834375000000 := rfl
  have hBridge11 : q11EdgeS002G000082P01AtanArgument = q11EdgeS002G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P01AtanMagnitude = q11EdgeS002G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P01AtanMagnitude = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt5 : (1 : Int) * 5530108834375000000 < (79273154373845219903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73743045539470219902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5530108834375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5530108834375000000 * (79273154373845219903 : Int) = (5530108834375000000 : Int) * 1 * (79273154373845219903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P01AtanMagnitude) = N3.frac (5530108834375000000) (79273154373845219903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P01AtanReduced = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hInt14 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5530108834375000000 : Int) * 79273154373845219903 = (5530108834375000000 : Int) * 79273154373845219903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P01AtanMagnitude) = q11EdgeS002G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P01AtanIndex_exact : atIdx q11EdgeS002G000082P01AtanReduced = q11EdgeS002G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P01AtanReduced = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79273154373845219903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79273154373845219902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5530108834375000000 : Int) * 8 < (1 : Int) * 79273154373845219903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35032283698845219902 rfl
  have hBridge13 : q11EdgeS002G000082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P01AtanIndex]
theorem q11EdgeS002G000082P01AtanRatio_exact : (q11EdgeS002G000082P01AtanReduced - (q11EdgeS002G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P01AtanReduced * ((q11EdgeS002G000082P01AtanIndex : Rat) / 4)) = q11EdgeS002G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P01AtanReduced = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5530108834375000000 : Int) * 1 - (0 : Int) * 79273154373845219903) * (79273154373845219903 : Int) = (5530108834375000000 : Int) * 79273154373845219903 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P01AtanReduced - ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5530108834375000000) (79273154373845219903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5530108834375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79273154373845219903 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P01AtanReduced * ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P01AtanReduced * ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5530108834375000000 : Int) * 1 * (79273154373845219903 : Int) = (5530108834375000000 : Int) * 79273154373845219903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P01AtanReduced - ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P01AtanReduced * ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5530108834375000000) (79273154373845219903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P01AtanRatio = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hInt35 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79273154373845219903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5530108834375000000 : Int) * 79273154373845219903 = (5530108834375000000 : Int) * 79273154373845219903 := rfl
  have hBridge38 : ((q11EdgeS002G000082P01AtanReduced - ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P01AtanReduced * ((q11EdgeS002G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P01AtanDown_exact : rdn q11EdgeS002G000082P01AtanRatio = q11EdgeS002G000082P01AtanDown := by
  have hBridge1 : q11EdgeS002G000082P01AtanRatio = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hInt2 : 0 < (79273154373845219903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76702119579 : Int) * 79273154373845219903 ≤ (5530108834375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74891306562543219163 rfl
  have hInt4 : (5530108834375000000 : Int) * 1099511627776 < ((76702119579 : Int)+1) * 79273154373845219903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4381847811302000739 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P01AtanRatio) = N3.frac (76702119579) 1099511627776 := root129_rdn_cert (76702119579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76702119579 : Int) * 1099511627776 = (76702119579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P01AtanRatio) = q11EdgeS002G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P01AtanUp_exact : rup q11EdgeS002G000082P01AtanRatio = q11EdgeS002G000082P01AtanUp := by
  have hBridge1 : q11EdgeS002G000082P01AtanRatio = N3.frac (5530108834375000000) (79273154373845219903) := rfl
  have hInt2 : 0 < (79273154373845219903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76702119580 : Int)-1) * 79273154373845219903 < (5530108834375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74891306562543219162 rfl
  have hInt4 : (5530108834375000000 : Int) * 1099511627776 ≤ (76702119580 : Int) * 79273154373845219903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4381847811302000740 rfl
  have hBridge5 : (rup q11EdgeS002G000082P01AtanRatio) = N3.frac (76702119580) 1099511627776 := root129_rup_cert (76702119580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P01AtanUp = N3.frac (19175529895) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76702119580 : Int) * 274877906944 = (19175529895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P01AtanRatio) = q11EdgeS002G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P01AtanH0 : Rat := ((992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G000082P01AtanH1 : Rat := ((819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G000082P01AtanH2 : Rat := ((135576098765938403120338267904820384250040218557217577639820174074197097477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G000082P01AtanH3 : Rat := ((16015910013573418594897107827814338513024718824855 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G000082P01AtanH4 : Rat := ((13245235079429719985532767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P01AtanP1 : Rat := ((5883215147911215137241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082P01AtanP2 : Rat := ((34612220476611981005014183005191134465092081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082P01AtanP3 : Rat := ((203631139810846345122187461108159345791370203095996272712117288521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082P01AtanP4 : Rat := ((1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082P01AtanP5 : Rat := ((7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082P01AtanP6 : Rat := ((41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082P01AtanH6_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 6 0 = q11EdgeS002G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P01AtanH5_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 5 1 = q11EdgeS002G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5883215147911215137241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH6)) = q11EdgeS002G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 5 0 q11EdgeS002G000082P01AtanH6 q11EdgeS002G000082P01AtanH5 q11EdgeS002G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b851e6ff33fedd31 : q11EdgeS002G000082P01AtanH4 = N3.frac (13245235079429719985532767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanH4_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 4 2 = q11EdgeS002G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH4 = N3.frac (13245235079429719985532767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b851e6ff33fedd31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5883215147911215137241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5883215147911215137241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH5) = N3.frac (-5883215147911215137241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5883215147911215137241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245235079429719985532767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH5)) = N3.frac (13245235079429719985532767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245235079429719985532767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245235079429719985532767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH5)) = q11EdgeS002G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 4 1 q11EdgeS002G000082P01AtanH5 q11EdgeS002G000082P01AtanH4 q11EdgeS002G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fddd0d697edb9b4a : q11EdgeS002G000082P01AtanH3 = N3.frac (16015910013573418594897107827814338513024718824855) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanH3_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 3 3 = q11EdgeS002G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH3 = N3.frac (16015910013573418594897107827814338513024718824855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fddd0d697edb9b4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH4 = N3.frac (13245235079429719985532767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b851e6ff33fedd31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5883215147911215137241 : Int) * (13245235079429719985532767 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8658285295216215049060761723539243312934163983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH4) = N3.frac (-8658285295216215049060761723539243312934163983) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8658285295216215049060761723539243312934163983 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16015910013573418594897107827814338513024718824855 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH4)) = N3.frac (16015910013573418594897107827814338513024718824855) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16015910013573418594897107827814338513024718824855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16015910013573418594897107827814338513024718824855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH4)) = q11EdgeS002G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 3 2 q11EdgeS002G000082P01AtanH4 q11EdgeS002G000082P01AtanH3 q11EdgeS002G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee3812b860af2126 : q11EdgeS002G000082P01AtanH2 = N3.frac (135576098765938403120338267904820384250040218557217577639820174074197097477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanH2_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 2 4 = q11EdgeS002G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH2 = N3.frac (135576098765938403120338267904820384250040218557217577639820174074197097477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee3812b860af2126
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH3 = N3.frac (16015910013573418594897107827814338513024718824855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fddd0d697edb9b4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5883215147911215137241 : Int) * (16015910013573418594897107827814338513024718824855 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-94225044399438051515127930476868293735208300441016427108700685066925055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH3) = N3.frac (-94225044399438051515127930476868293735208300441016427108700685066925055) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-94225044399438051515127930476868293735208300441016427108700685066925055 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135576098765938403120338267904820384250040218557217577639820174074197097477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH3)) = N3.frac (135576098765938403120338267904820384250040218557217577639820174074197097477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135576098765938403120338267904820384250040218557217577639820174074197097477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135576098765938403120338267904820384250040218557217577639820174074197097477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH3)) = q11EdgeS002G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 2 3 q11EdgeS002G000082P01AtanH3 q11EdgeS002G000082P01AtanH2 q11EdgeS002G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be742495dc4d80ae : q11EdgeS002G000082P01AtanH1 = N3.frac (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanH1_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 1 5 = q11EdgeS002G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH1 = N3.frac (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be742495dc4d80ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH2 = N3.frac (135576098765938403120338267904820384250040218557217577639820174074197097477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee3812b860af2126
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5883215147911215137241 : Int) * (135576098765938403120338267904820384250040218557217577639820174074197097477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-797623357954475814350170094236834656361431981134867691557623208489659378525701902413388409840957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH2) = N3.frac (-797623357954475814350170094236834656361431981134867691557623208489659378525701902413388409840957) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-797623357954475814350170094236834656361431981134867691557623208489659378525701902413388409840957 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH2)) = N3.frac (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH2)) = q11EdgeS002G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 1 4 q11EdgeS002G000082P01AtanH2 q11EdgeS002G000082P01AtanH1 q11EdgeS002G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3de281c94c2b2608 : q11EdgeS002G000082P01AtanH0 = N3.frac (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanH0_exact : hsum (-q11EdgeS002G000082P01AtanDown ^ 2) 0 6 = q11EdgeS002G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge8 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (-5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P01AtanH0 = N3.frac (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3de281c94c2b2608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P01AtanH1 = N3.frac (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be742495dc4d80ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5883215147911215137241 : Int) * (819962138755686954279032846592567060152956945163906713354938149386085616289969506051600238241058889 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1608004558480378378201129893532173357807243109851638979648084224921936287377962368971441104639040061400095484993765995083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH1) = N3.frac (-1608004558480378378201129893532173357807243109851638979648084224921936287377962368971441104639040061400095484993765995083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1608004558480378378201129893532173357807243109851638979648084224921936287377962368971441104639040061400095484993765995083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH1)) = N3.frac (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P01AtanDown ^ 2)) * q11EdgeS002G000082P01AtanH1)) = q11EdgeS002G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P01AtanDown ^ 2) 0 5 q11EdgeS002G000082P01AtanH1 q11EdgeS002G000082P01AtanH0 q11EdgeS002G000082P01AtanH1_exact hBridge33
theorem q11EdgeS002G000082P01AtanP0_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f091edd7ca293e3d : q11EdgeS002G000082P01AtanP1 = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP1_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP1 = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f091edd7ca293e3d
  have hBridge2 : q11EdgeS002G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP0 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5883215147911215137241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5883215147911215137241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP0 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 0 q11EdgeS002G000082P01AtanP0 q11EdgeS002G000082P01AtanP1 q11EdgeS002G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00bdffe727065448 : q11EdgeS002G000082P01AtanP2 = N3.frac (34612220476611981005014183005191134465092081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP2_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP2 = N3.frac (34612220476611981005014183005191134465092081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00bdffe727065448
  have hBridge2 : q11EdgeS002G000082P01AtanP1 = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f091edd7ca293e3d
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5883215147911215137241 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34612220476611981005014183005191134465092081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP1 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (34612220476611981005014183005191134465092081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34612220476611981005014183005191134465092081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34612220476611981005014183005191134465092081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP1 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 1 q11EdgeS002G000082P01AtanP1 q11EdgeS002G000082P01AtanP2 q11EdgeS002G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6aa1f04275600022 : q11EdgeS002G000082P01AtanP3 = N3.frac (203631139810846345122187461108159345791370203095996272712117288521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP3_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP3 = N3.frac (203631139810846345122187461108159345791370203095996272712117288521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6aa1f04275600022
  have hBridge2 : q11EdgeS002G000082P01AtanP2 = N3.frac (34612220476611981005014183005191134465092081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00bdffe727065448
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34612220476611981005014183005191134465092081 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (203631139810846345122187461108159345791370203095996272712117288521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP2 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (203631139810846345122187461108159345791370203095996272712117288521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203631139810846345122187461108159345791370203095996272712117288521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (203631139810846345122187461108159345791370203095996272712117288521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP2 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 2 q11EdgeS002G000082P01AtanP2 q11EdgeS002G000082P01AtanP3 q11EdgeS002G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_890c94f4c0c8704c : q11EdgeS002G000082P01AtanP4 = N3.frac (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP4_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP4 = N3.frac (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_890c94f4c0c8704c
  have hBridge2 : q11EdgeS002G000082P01AtanP3 = N3.frac (203631139810846345122187461108159345791370203095996272712117288521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6aa1f04275600022
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203631139810846345122187461108159345791370203095996272712117288521 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP3 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP3 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 3 q11EdgeS002G000082P01AtanP3 q11EdgeS002G000082P01AtanP4 q11EdgeS002G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5ddd03c99be7674 : q11EdgeS002G000082P01AtanP5 = N3.frac (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP5_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP5 = N3.frac (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5ddd03c99be7674
  have hBridge2 : q11EdgeS002G000082P01AtanP4 = N3.frac (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_890c94f4c0c8704c
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1198005806321597709521724448115873766737200648959011742043027489004312845930351808910561 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP4 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP4 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 4 q11EdgeS002G000082P01AtanP4 q11EdgeS002G000082P01AtanP5 q11EdgeS002G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0666490b8bb11809 : q11EdgeS002G000082P01AtanP6 = N3.frac (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanP6_exact : (q11EdgeS002G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P01AtanP6 = N3.frac (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0666490b8bb11809
  have hBridge2 : q11EdgeS002G000082P01AtanP5 = N3.frac (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5ddd03c99be7674
  have hBridge3 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76702119579 : Int) * (76702119579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5883215147911215137241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P01AtanDown ^ 2) = (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanDown) := pow_two q11EdgeS002G000082P01AtanDown
  have hBridge10 : (q11EdgeS002G000082P01AtanDown ^ 2) = N3.frac (5883215147911215137241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7048125907036813023121564920979753551069134524561957573059736197357017066624323617566786855351316448309302201 : Int) * (5883215147911215137241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P01AtanP5 * (q11EdgeS002G000082P01AtanDown ^ 2)) = N3.frac (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P01AtanP5 * (q11EdgeS002G000082P01AtanDown ^ 2)) = q11EdgeS002G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P01AtanDown ^ 2) 5 q11EdgeS002G000082P01AtanP5 q11EdgeS002G000082P01AtanP6 q11EdgeS002G000082P01AtanP5_exact hBridge19
def q11EdgeS002G000082P01AtanSeries : QI := ⟨((1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Rat) / (5005 * 2 ^ 520)), ((1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082P01AtanShifted : QI := ⟨((1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Rat) / (5005 * 2 ^ 520)), ((1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082P01AtanPositive : QI := ⟨((491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G000082P01AtanValue : QI := ⟨((206316345963 : Rat) / 137438953472), ((825265383853 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_50fde263ca6229dc : q11EdgeS002G000082P01AtanSeries.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d23a837d71cddfcd : q11EdgeS002G000082P01AtanSeries.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanSeries_exact : atser q11EdgeS002G000082P01AtanRatio = q11EdgeS002G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P01AtanRatio q11EdgeS002G000082P01AtanDown q11EdgeS002G000082P01AtanUp q11EdgeS002G000082P01AtanH0 q11EdgeS002G000082P01AtanP6 q11EdgeS002G000082P01AtanSeries
    q11EdgeS002G000082P01AtanDown_exact q11EdgeS002G000082P01AtanUp_exact q11EdgeS002G000082P01AtanH0_exact q11EdgeS002G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01AtanDown = N3.frac (76702119579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P01AtanUp = N3.frac (19175529895) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G000082P01AtanH0 = N3.frac (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3de281c94c2b2608
  have hBridge7 : q11EdgeS002G000082P01AtanP6 = N3.frac (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0666490b8bb11809
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76702119579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76702119579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (76702119579 : Int) * (992558198504979428639327751327627398259129487129399413460155768043227398189105897563442019908214025041422625724514018954677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (76131317630845751162428814444504852707628406350244135257673329872418214736989848610005254549833130753052098666597835793523507835320983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) = N3.frac (76131317630845751162428814444504852707628406350244135257673329872418214736989848610005254549833130753052098666597835793523507835320983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76702119579 : Int) * (41465641100664451279908049151954917057674227731303370851874214587458230976467658633337217997293280217965873882639820034501158367441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) = N3.frac (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat)) = N3.frac (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((76131317630845751162428814444504852707628406350244135257673329872418214736989848610005254549833130753052098666597835793523507835320983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) - ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat))) = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((76131317630845751162428814444504852707628406350244135257673329872418214736989848610005254549833130753052098666597835793523507835320983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3180502562123061918425926786177855589774755455072909032606239103553927386024824287520383010659580077611573642687472488473347754713476002227339 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1196482502347755512542335466418118148372545201566611667018572151075346676994164561824381141319431690095393585815092450226023439964573395730497131866818599908619 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) + ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat))) = N3.frac (1196482502347755512542335466418118148372545201566611667018572151075346676994164561824381141319431690095393585815092450226023439964573395730497131866818599908619) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19175529895 : Int) * 1099511627776 - (76702119579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082P01AtanUp - q11EdgeS002G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1196482502347755512542335466418118148372545201566611667018572151075346676994164561824381141319431690095393585815092450226023439964573395730497131866818599908619 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) + ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P01AtanUp - q11EdgeS002G000082P01AtanDown)) = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P01AtanSeries.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50fde263ca6229dc
  have hBridge52 : q11EdgeS002G000082P01AtanSeries.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23a837d71cddfcd
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) - ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat))) = q11EdgeS002G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanH0) + ((q11EdgeS002G000082P01AtanDown * q11EdgeS002G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P01AtanUp - q11EdgeS002G000082P01AtanDown)) = q11EdgeS002G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c350ee7bd65f6828 : q11EdgeS002G000082P01AtanShifted.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03b2feb5e1a0fcbc : q11EdgeS002G000082P01AtanShifted.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanShifted_exact : atanS q11EdgeS002G000082P01AtanReduced = q11EdgeS002G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P01AtanReduced q11EdgeS002G000082P01AtanRatio q11EdgeS002G000082P01AtanIndex q11EdgeS002G000082P01AtanSeries q11EdgeS002G000082P01AtanShifted
    q11EdgeS002G000082P01AtanIndex_exact q11EdgeS002G000082P01AtanRatio_exact q11EdgeS002G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01AtanSeries.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50fde263ca6229dc
  have hBridge5 : q11EdgeS002G000082P01AtanSeries.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23a837d71cddfcd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P01AtanSeries.lo) = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P01AtanSeries.hi) = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P01AtanShifted.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c350ee7bd65f6828
  have hBridge17 : q11EdgeS002G000082P01AtanShifted.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b2feb5e1a0fcbc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P01AtanSeries.lo) = q11EdgeS002G000082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P01AtanSeries.hi) = q11EdgeS002G000082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20956cfbcc162ea8 : q11EdgeS002G000082P01AtanPositive.lo = N3.frac (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7bb1caf3c919b94 : q11EdgeS002G000082P01AtanPositive.hi = N3.frac (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P01AtanPositive_exact : atanP q11EdgeS002G000082P01AtanMagnitude = q11EdgeS002G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P01AtanMagnitude q11EdgeS002G000082P01AtanReduced q11EdgeS002G000082P01AtanShifted q11EdgeS002G000082P01AtanPositive
    q11EdgeS002G000082P01AtanReduced_exact q11EdgeS002G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01AtanMagnitude = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt7 : (1 : Int) * 5530108834375000000 < (79273154373845219903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73743045539470219902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P01AtanShifted.lo = N3.frac (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c350ee7bd65f6828
  have hBridge24 : q11EdgeS002G000082P01AtanShifted.hi = N3.frac (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b2feb5e1a0fcbc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1196482502363379864036667007536183042507659998926883400722610331685396757577089547377174068248133822141226363130747384016286080112165112848771969734776582239499 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P01AtanShifted.hi) = N3.frac (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1196482502347753063555362631660440960408919844617807540456871744935391570190054825300293902204730299400475377938432689314318570610757271252726002490296884857589 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P01AtanShifted.lo) = N3.frac (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P01AtanPositive.lo = N3.frac (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20956cfbcc162ea8
  have hBridge46 : q11EdgeS002G000082P01AtanPositive.hi = N3.frac (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7bb1caf3c919b94
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P01AtanShifted.hi) = q11EdgeS002G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P01AtanShifted.lo) = q11EdgeS002G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P01AtanValue_exact : atanI q11EdgeS002G000082P01AtanArgument = q11EdgeS002G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P01AtanArgument q11EdgeS002G000082P01AtanMagnitude q11EdgeS002G000082P01AtanPositive q11EdgeS002G000082P01AtanValue
    q11EdgeS002G000082P01AtanMagnitude_exact q11EdgeS002G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01AtanArgument = N3.frac (79273154373845219903) (5530108834375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5530108834375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530108834374999999 rfl
  have hInt7 : (0 : Int) * 5530108834375000000 ≤ (79273154373845219903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79273154373845219903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P01AtanPositive.lo = N3.frac (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20956cfbcc162ea8
  have hBridge10 : q11EdgeS002G000082P01AtanPositive.hi = N3.frac (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7bb1caf3c919b94
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1650530767704 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13789983742559603765597251972258513209243932722987853296561233755908877035923946709170861723082250655187613915148025394985342385193917301859685384276310008901416527748661248 rfl
  have hInt13 : (491876084648453440162030013299518655440358966048924949682307560019094872437519436464230535905457319461936736905412719741601796419969250151521989441870566890603166012086968673 : Int) * 1099511627776 < ((1650530767704 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313876416107844197422723036680184161927641936085922932130716232190514115984183976234644474518740755475616143166020737713037304995049210542778500227420227591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P01AtanPositive.lo) = N3.frac (1650530767704) 1099511627776 := root129_rdn_cert (1650530767704 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1650530767706 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13841344523205230678015384572526577445695785285645880836839975093974830019329730848777113985117236220713222273013259763589039600593302172792280606731985087319828135344603135 rfl
  have hInt17 : (491876084648751497729000841481703377123049609131688274284374027226870909583555259258380683822740696042993990031482573425476325869388152469183951114068407617219354681844670111 : Int) * 1099511627776 ≤ (1650530767706 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 313825055327198570510304904079916097691190083523264904590437490852448163000778192095038222256705769910090534808155503344433607779649825671845905004964552512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G000082P01AtanPositive.hi) = N3.frac (1650530767706) 1099511627776 := root129_rup_cert (1650530767706 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P01AtanValue.lo = N3.frac (206316345963) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G000082P01AtanValue.hi = N3.frac (825265383853) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650530767704 : Int) * 137438953472 = (206316345963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P01AtanPositive.lo) = q11EdgeS002G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650530767706 : Int) * 549755813888 = (825265383853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P01AtanPositive.hi) = q11EdgeS002G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P01 : EV := ⟨⟨((-419962704941 : Rat) / 1099511627776), ((-419962704937 : Rat) / 1099511627776)⟩, ⟨((1553278673035 : Rat) / 2199023255552), ((1553278673037 : Rat) / 2199023255552)⟩, ⟨((206316345963 : Rat) / 137438953472), ((825265383853 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G000082P01AtU_exact : edge q11EdgeS002G000082P01U q11EdgeS002G000082Y = q11EdgeS002G000082P01 := by
  refine q11Edge082_exact q11EdgeS002G000082P01U q11EdgeS002G000082Y q11EdgeS002G000082P01LogArgument q11EdgeS002G000082P01AtanArgument q11EdgeS002G000082P01LogValue q11EdgeS002G000082P01AtanValue q11EdgeS002G000082P01
    q11EdgeS002G000082P01LogArgument_exact q11EdgeS002G000082P01AtanArgument_exact q11EdgeS002G000082P01LogValue_exact q11EdgeS002G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P01U = N3.frac (79273154373845219903) (39211791938603922500) := rfl
  have hBridge5 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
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
  have hInt17 : 0 < (39211791938603922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39211791938603922499 rfl
  have hInt18 : (0 : Int) * 39211791938603922500 ≤ (79273154373845219903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79273154373845219903 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P01LogValue.lo = N3.frac (1553278673035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P01LogValue.hi = N3.frac (1553278673037) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1553278673035 : Int) * (2199023255552 : Int) = (1553278673035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) = N3.frac (1553278673035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1553278673037 : Int) * (2199023255552 : Int) = (1553278673037 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) = N3.frac (1553278673037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P01AtanValue.lo = N3.frac (206316345963) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G000082P01AtanValue.hi = N3.frac (825265383853) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1553278673035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645744582517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-645744582517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79273154373845219903 : Int) * (-645744582517 : Int) * (86227642364856466961827102720000 : Int) = (-51190209975944374070238794235851 : Int) * 39211791938603922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-51190209975944374070238794235851) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (206316345963 : Int) * (134730691195088229627854848 : Int) = (28523796187148879171953125 : Int) * 15684716775441569 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.lo) = N3.frac (28523796187148879171953125) (134730691195088229627854848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51190209975944374070238794235851 : Int) * 134730691195088229627854848 + (28523796187148879171953125 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (-32934980416169091400188794235851 : Int) * 86227642364856466961827102720000 * 134730691195088229627854848 := rfl
  have hBridge57 : ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.lo)) = N3.frac (-32934980416169091400188794235851) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1553278673037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645744582515 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-645744582515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39211791938603922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79273154373845219903 : Int) * (-645744582515 : Int) * (17245528472971293392365420544000 : Int) = (-10238041995157165552298220759209 : Int) * 39211791938603922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-10238041995157165552298220759209) (17245528472971293392365420544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (825265383853 : Int) * (538922764780352918511419392 : Int) = (114095184748733769408671875 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.hi) = N3.frac (114095184748733769408671875) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10238041995157165552298220759209 : Int) * 538922764780352918511419392 + (114095184748733769408671875 : Int) * 17245528472971293392365420544000) * (17245528472971293392365420544000 : Int) = (-6586996083197684931220720759209 : Int) * 17245528472971293392365420544000 * 538922764780352918511419392 := rfl
  have hBridge77 : ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.hi)) = N3.frac (-6586996083197684931220720759209) (17245528472971293392365420544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-419962704941 : Int) * 86227642364856466961827102720000 ≤ (-32934980416169091400188794235851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77528307025006065880999472922624 rfl
  have hInt80 : (-32934980416169091400188794235851 : Int) * 1099511627776 < ((-419962704941 : Int)+1) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8699335339850401080827629797375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.lo))) = N3.frac (-419962704941) 1099511627776 := root129_rdn_cert (-419962704941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17245528472971293392365420544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-419962704937 : Int)-1) * 17245528472971293392365420544000 < (-6586996083197684931220720759209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3498113160906885096313314082815 rfl
  have hInt84 : (-6586996083197684931220720759209 : Int) * 1099511627776 ≤ (-419962704937 : Int) * 17245528472971293392365420544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13747415312064408296052106461184 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.hi))) = N3.frac (-419962704937) 1099511627776 := root129_rup_cert (-419962704937 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P01.g.lo = N3.frac (-419962704941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-419962704941 : Int) * 1099511627776 = (-419962704941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.lo))) = q11EdgeS002G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P01.g.hi = N3.frac (-419962704937) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-419962704937 : Int) * 1099511627776 = (-419962704937 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P01AtanValue.hi))) = q11EdgeS002G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P01.l.lo = N3.frac (1553278673035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1553278673035 : Int) * 2199023255552 = (1553278673035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.lo) = q11EdgeS002G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P01.l.hi = N3.frac (1553278673037) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1553278673037 : Int) * 2199023255552 = (1553278673037 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P01LogValue.hi) = q11EdgeS002G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P01.a.lo = N3.frac (206316345963) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206316345963 : Int) * 137438953472 = (206316345963 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G000082P01AtanValue.lo = q11EdgeS002G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P01.a.hi = N3.frac (825265383853) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825265383853 : Int) * 549755813888 = (825265383853 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G000082P01AtanValue.hi = q11EdgeS002G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P01_exact : edge (q11EdgeS002G000082X - pinnedEdge 1) q11EdgeS002G000082Y = q11EdgeS002G000082P01 := by
  rw [q11EdgeS002G000082P01U_exact]
  exact q11EdgeS002G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
