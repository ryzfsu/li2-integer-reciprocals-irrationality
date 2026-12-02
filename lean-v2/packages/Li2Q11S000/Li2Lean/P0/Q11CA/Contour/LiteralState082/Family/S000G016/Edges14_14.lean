/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082E0U : Rat := ((12031879708750505478961 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082E0LogArgument : Rat := ((144787128638141556599293112120726480013639521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082E0AtanArgument : Rat := ((12031879708750505478961 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082E0U_exact : q11EdgeS000G016082X = q11EdgeS000G016082E0U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082E0U = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031879708750505478961 : Int) * 5000800873831521445000 = (12031879708750505478961 : Int) * 5000800873831521445000 := rfl
  have hBridge6 : q11EdgeS000G016082X = q11EdgeS000G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G016082E0LogArgument_exact : q11EdgeS000G016082E0U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082E0LogArgument := by
  have hBridge1 : q11EdgeS000G016082E0U = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031879708750505478961 : Int) * (12031879708750505478961 : Int) * (25008009379714108465839870883494888025000000 : Int) = (144766129325842148550670612120726480013639521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082E0U * q11EdgeS000G016082E0U) = N3.frac (144766129325842148550670612120726480013639521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0U ^ 2) = (q11EdgeS000G016082E0U * q11EdgeS000G016082E0U) := pow_two q11EdgeS000G016082E0U
  have hBridge8 : (q11EdgeS000G016082E0U ^ 2) = N3.frac (144766129325842148550670612120726480013639521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144766129325842148550670612120726480013639521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082E0U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082E0LogArgument = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 = (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082E0U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082E0AtanArgument_exact : q11EdgeS000G016082E0U / q11EdgeS000G016082Y = q11EdgeS000G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G016082E0U = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031879708750505478961 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (12031879708750505478961 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082E0U / q11EdgeS000G016082Y) = N3.frac (12031879708750505478961) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082E0AtanArgument = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031879708750505478961 : Int) * 144911394650000000000 = (12031879708750505478961 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082E0U / q11EdgeS000G016082Y) = q11EdgeS000G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082E0LogK : Int := 3
def q11EdgeS000G016082E0LogDown : Rat := ((795720728271 : Rat) / 1099511627776)
def q11EdgeS000G016082E0LogUp : Rat := ((49732545517 : Rat) / 68719476736)
def q11EdgeS000G016082E0LogY : Rat := ((-303790899505 : Rat) / 1895232356047)
theorem q11EdgeS000G016082E0LogK_exact : logRed q11EdgeS000G016082E0LogArgument = q11EdgeS000G016082E0LogK := by
  have hBridge1 : q11EdgeS000G016082E0LogArgument = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9013684593931037593853796788591205104742881 : Int) * 144787128638141556599293112120726480013639521 + (-52185901364215154822646100323937434494983029 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082E0LogArgument.num = (144787128638141556599293112120726480013639521 : Int) ∧ q11EdgeS000G016082E0LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (9013684593931037593853796788591205104742881) (-52185901364215154822646100323937434494983029) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144787128638141556599293112120726480013639521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144787128638141556599293112120726480013639521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144787128638141556599293112120726480013639521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144787128638141556599293112120726480013639521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082E0LogArgument / pow2z (2 : Int)) = N3.frac (144787128638141556599293112120726480013639521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100032037518856433863359483533979552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100032037518856433863359483533979552099999999 rfl
  have hInt41 : (4 : Int) * 100032037518856433863359483533979552100000000 < (144787128638141556599293112120726480013639521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34233235838998934344441402226261231640918562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144787128638141556599293112120726480013639521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G016082E0LogDown_exact : rdn (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK) = q11EdgeS000G016082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogArgument = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200064075037712867726718967067959104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144787128638141556599293112120726480013639521 : Int) * 1 * (200064075037712867726718967067959104200000000 : Int) = (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK) = N3.frac (144787128638141556599293112120726480013639521) (200064075037712867726718967067959104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200064075037712867726718967067959104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795720728271 : Int) * 200064075037712867726718967067959104200000000 ≤ (144787128638141556599293112120726480013639521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63254078306495998139563523794745578594935296 rfl
  have hInt18 : (144787128638141556599293112120726480013639521 : Int) * 1099511627776 < ((795720728271 : Int)+1) * 200064075037712867726718967067959104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136809996731216869587155443273213525605064703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK)) = N3.frac (795720728271) 1099511627776 := root129_rdn_cert (795720728271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082E0LogDown = N3.frac (795720728271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795720728271 : Int) * 1099511627776 = (795720728271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK)) = q11EdgeS000G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082E0LogUp_exact : rup (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK) = q11EdgeS000G016082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogArgument = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200064075037712867726718967067959104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144787128638141556599293112120726480013639521 : Int) * 1 * (200064075037712867726718967067959104200000000 : Int) = (144787128638141556599293112120726480013639521 : Int) * 25008009379714108465839870883494888025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK) = N3.frac (144787128638141556599293112120726480013639521) (200064075037712867726718967067959104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200064075037712867726718967067959104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795720728272 : Int)-1) * 200064075037712867726718967067959104200000000 < (144787128638141556599293112120726480013639521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63254078306495998139563523794745578594935295 rfl
  have hInt18 : (144787128638141556599293112120726480013639521 : Int) * 1099511627776 ≤ (795720728272 : Int) * 200064075037712867726718967067959104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136809996731216869587155443273213525605064704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK)) = N3.frac (795720728272) 1099511627776 := root129_rup_cert (795720728272 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082E0LogUp = N3.frac (49732545517) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795720728272 : Int) * 68719476736 = (49732545517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082E0LogArgument / pow2z q11EdgeS000G016082E0LogK)) = q11EdgeS000G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082E0LogY_exact : logCoordinate q11EdgeS000G016082E0LogDown = q11EdgeS000G016082E0LogY := by
  have hBridge1 : q11EdgeS000G016082E0LogDown = N3.frac (795720728271) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795720728271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303790899505 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082E0LogDown - (1 : Rat)) = N3.frac (-303790899505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795720728271 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895232356047 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082E0LogDown + (1 : Rat)) = N3.frac (1895232356047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303790899505 : Int) * 1099511627776 * (1895232356047 : Int) = (-303790899505 : Int) * 1099511627776 * (1895232356047 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082E0LogDown - (1 : Rat)) / (q11EdgeS000G016082E0LogDown + (1 : Rat))) = N3.frac (-303790899505) (1895232356047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082E0LogDown = ((q11EdgeS000G016082E0LogDown - (1 : Rat)) / (q11EdgeS000G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082E0LogDown = N3.frac (-303790899505) (1895232356047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt23 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303790899505 : Int) * 1895232356047 = (-303790899505 : Int) * 1895232356047 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082E0LogDown = q11EdgeS000G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082E0LogH0 : Rat := ((417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732 : Rat) / 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957)
def q11EdgeS000G016082E0LogH1 : Rat := ((39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151 : Rat) / 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373)
def q11EdgeS000G016082E0LogH2 : Rat := ((32716424433877145531794483226227455834748676228348052176483095005342926123872 : Rat) / 160575030119677315584907962116071248443969649836090827398814749464254149794985)
def q11EdgeS000G016082E0LogH3 : Rat := ((1303338409540059470741622224744355789228451335363119 : Rat) / 8940938001876917733580491378886661956644606024354933)
def q11EdgeS000G016082E0LogH4 : Rat := ((40341562713080601435333524 : Rat) / 355598662657338795169154691)
def q11EdgeS000G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082E0LogP1 : Rat := ((92288910622057009245025 : Rat) / 3591905683407462577466209)
def q11EdgeS000G016082E0LogP2 : Rat := ((8517243023806027069121483096365118320487250625 : Rat) / 12901786438494830784387433447166900370338536831681)
def q11EdgeS000G016082E0LogP3 : Rat := ((786047080170373012041546799245779546999234699138334412898269209390625 : Rat) / 46342000034538907816712254578952741253670894613590426377724314419698167329)
def q11EdgeS000G016082E0LogP4 : Rat := ((72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625 : Rat) / 166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761)
def q11EdgeS000G016082E0LogP5 : Rat := ((6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625 : Rat) / 597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049)
def q11EdgeS000G016082E0LogP6 : Rat := ((617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625 : Rat) / 2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241)
theorem q11EdgeS000G016082E0LogH6_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 6 0 = q11EdgeS000G016082E0LogH6 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082E0LogH5_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 5 1 = q11EdgeS000G016082E0LogH5 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3591905683407462577466209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH6)) = q11EdgeS000G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 5 0 q11EdgeS000G016082E0LogH6 q11EdgeS000G016082E0LogH5 q11EdgeS000G016082E0LogH6_exact hBridge32
theorem q11EdgeS000G016082E0LogH4_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 4 2 = q11EdgeS000G016082E0LogH4 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH4 = N3.frac (40341562713080601435333524) (355598662657338795169154691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39510962517482088352128299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (1 : Int) * (39510962517482088352128299 : Int) = (92288910622057009245025 : Int) * 3591905683407462577466209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH5) = N3.frac (92288910622057009245025) (39510962517482088352128299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39510962517482088352128299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355598662657338795169154691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39510962517482088352128299 + (92288910622057009245025 : Int) * 9) * (355598662657338795169154691 : Int) = (40341562713080601435333524 : Int) * 9 * 39510962517482088352128299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH5)) = N3.frac (40341562713080601435333524) (355598662657338795169154691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355598662657338795169154691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355598662657338795169154691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40341562713080601435333524 : Int) * 355598662657338795169154691 = (40341562713080601435333524 : Int) * 355598662657338795169154691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH5)) = q11EdgeS000G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 4 1 q11EdgeS000G016082E0LogH5 q11EdgeS000G016082E0LogH4 q11EdgeS000G016082E0LogH5_exact hBridge32
theorem q11EdgeS000G016082E0LogH3_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 3 3 = q11EdgeS000G016082E0LogH3 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH3 = N3.frac (1303338409540059470741622224744355789228451335363119) (8940938001876917733580491378886661956644606024354933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH4 = N3.frac (40341562713080601435333524) (355598662657338795169154691) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355598662657338795169154691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1277276857410988247654355911269523136663515146336419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (40341562713080601435333524 : Int) * (1277276857410988247654355911269523136663515146336419 : Int) = (3723078875581603298180901924976093223562312718100 : Int) * 3591905683407462577466209 * 355598662657338795169154691 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH4) = N3.frac (3723078875581603298180901924976093223562312718100) (1277276857410988247654355911269523136663515146336419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1277276857410988247654355911269523136663515146336419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8940938001876917733580491378886661956644606024354933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1277276857410988247654355911269523136663515146336419 + (3723078875581603298180901924976093223562312718100 : Int) * 7) * (8940938001876917733580491378886661956644606024354933 : Int) = (1303338409540059470741622224744355789228451335363119 : Int) * 7 * 1277276857410988247654355911269523136663515146336419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH4)) = N3.frac (1303338409540059470741622224744355789228451335363119) (8940938001876917733580491378886661956644606024354933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8940938001876917733580491378886661956644606024354933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8940938001876917733580491378886661956644606024354933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1303338409540059470741622224744355789228451335363119 : Int) * 8940938001876917733580491378886661956644606024354933 = (1303338409540059470741622224744355789228451335363119 : Int) * 8940938001876917733580491378886661956644606024354933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH4)) = q11EdgeS000G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 3 2 q11EdgeS000G016082E0LogH4 q11EdgeS000G016082E0LogH3 q11EdgeS000G016082E0LogH4_exact hBridge32
theorem q11EdgeS000G016082E0LogH2_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 2 4 = q11EdgeS000G016082E0LogH2 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH2 = N3.frac (32716424433877145531794483226227455834748676228348052176483095005342926123872) (160575030119677315584907962116071248443969649836090827398814749464254149794985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH3 = N3.frac (1303338409540059470741622224744355789228451335363119) (8940938001876917733580491378886661956644606024354933) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8940938001876917733580491378886661956644606024354933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32115006023935463116981592423214249688793929967218165479762949892850829958997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (1303338409540059470741622224744355789228451335363119 : Int) * (32115006023935463116981592423214249688793929967218165479762949892850829958997 : Int) = (120283681988336482962578160602641229190949252225977339344029022498419232975 : Int) * 3591905683407462577466209 * 8940938001876917733580491378886661956644606024354933 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH3) = N3.frac (120283681988336482962578160602641229190949252225977339344029022498419232975) (32115006023935463116981592423214249688793929967218165479762949892850829958997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32115006023935463116981592423214249688793929967218165479762949892850829958997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160575030119677315584907962116071248443969649836090827398814749464254149794985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32115006023935463116981592423214249688793929967218165479762949892850829958997 + (120283681988336482962578160602641229190949252225977339344029022498419232975 : Int) * 5) * (160575030119677315584907962116071248443969649836090827398814749464254149794985 : Int) = (32716424433877145531794483226227455834748676228348052176483095005342926123872 : Int) * 5 * 32115006023935463116981592423214249688793929967218165479762949892850829958997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH3)) = N3.frac (32716424433877145531794483226227455834748676228348052176483095005342926123872) (160575030119677315584907962116071248443969649836090827398814749464254149794985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160575030119677315584907962116071248443969649836090827398814749464254149794985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160575030119677315584907962116071248443969649836090827398814749464254149794985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32716424433877145531794483226227455834748676228348052176483095005342926123872 : Int) * 160575030119677315584907962116071248443969649836090827398814749464254149794985 = (32716424433877145531794483226227455834748676228348052176483095005342926123872 : Int) * 160575030119677315584907962116071248443969649836090827398814749464254149794985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH3)) = q11EdgeS000G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 2 3 q11EdgeS000G016082E0LogH3 q11EdgeS000G016082E0LogH2 q11EdgeS000G016082E0LogH3_exact hBridge32
theorem q11EdgeS000G016082E0LogH1_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 1 5 = q11EdgeS000G016082E0LogH1 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH1 = N3.frac (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151) (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH2 = N3.frac (32716424433877145531794483226227455834748676228348052176483095005342926123872) (160575030119677315584907962116071248443969649836090827398814749464254149794985) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160575030119677315584907962116071248443969649836090827398814749464254149794985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (32716424433877145531794483226227455834748676228348052176483095005342926123872 : Int) * (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) = (603872634090273994313832104167670706679552047161379000643127442439907706162380371425586058469947360 : Int) * 3591905683407462577466209 * 160575030119677315584907962116071248443969649836090827398814749464254149794985 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH2) = N3.frac (603872634090273994313832104167670706679552047161379000643127442439907706162380371425586058469947360) (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 + (603872634090273994313832104167670706679552047161379000643127442439907706162380371425586058469947360 : Int) * 3) * (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) = (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151 : Int) * 3 * 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH2)) = N3.frac (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151) (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151 : Int) * 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 = (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151 : Int) * 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH2)) = q11EdgeS000G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 1 4 q11EdgeS000G016082E0LogH2 q11EdgeS000G016082E0LogH1 q11EdgeS000G016082E0LogH2_exact hBridge32
theorem q11EdgeS000G016082E0LogH0_exact : hsum (q11EdgeS000G016082E0LogY ^ 2) 0 6 = q11EdgeS000G016082E0LogH0 := by
  have hBridge1 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt2 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge6 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge8 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E0LogH0 = N3.frac (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732) (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E0LogH1 = N3.frac (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151) (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373) := rfl
  have hInt19 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92288910622057009245025 : Int) * (39055230187436503035973381423527572379476659543330261383029170687992775647364266850835190905010958151 : Int) * (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) = (3604364648092190245174442393245258218173108966403154836171451460718629925669773341245596781969192357252417801135540379948775 : Int) * 3591905683407462577466209 * 115354072660038687124978647958079705018391322488506647147158129736658603823605659438228814539623032373 := rfl
  have hBridge23 : ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH1) = N3.frac (3604364648092190245174442393245258218173108966403154836171451460718629925669773341245596781969192357252417801135540379948775) (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 + (3604364648092190245174442393245258218173108966403154836171451460718629925669773341245596781969192357252417801135540379948775 : Int) * 1) * (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) = (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732 : Int) * 1 * 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH1)) = N3.frac (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732) (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732 : Int) * 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 = (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732 : Int) * 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082E0LogY ^ 2) * q11EdgeS000G016082E0LogH1)) = q11EdgeS000G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 0 5 q11EdgeS000G016082E0LogH1 q11EdgeS000G016082E0LogH0 q11EdgeS000G016082E0LogH1_exact hBridge32
theorem q11EdgeS000G016082E0LogP0_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082E0LogP0 := by
  have hBridge1 : q11EdgeS000G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082E0LogP1_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082E0LogP1 := by
  have hBridge1 : q11EdgeS000G016082E0LogP1 = N3.frac (92288910622057009245025) (3591905683407462577466209) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92288910622057009245025 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP0 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92288910622057009245025 : Int) * 3591905683407462577466209 = (92288910622057009245025 : Int) * 3591905683407462577466209 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP0 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 0 q11EdgeS000G016082E0LogP0 q11EdgeS000G016082E0LogP1 q11EdgeS000G016082E0LogP0_exact hBridge19
theorem q11EdgeS000G016082E0LogP2_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082E0LogP2 := by
  have hBridge1 : q11EdgeS000G016082E0LogP2 = N3.frac (8517243023806027069121483096365118320487250625) (12901786438494830784387433447166900370338536831681) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP1 = N3.frac (92288910622057009245025) (3591905683407462577466209) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12901786438494830784387433447166900370338536831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92288910622057009245025 : Int) * (92288910622057009245025 : Int) * (12901786438494830784387433447166900370338536831681 : Int) = (8517243023806027069121483096365118320487250625 : Int) * 3591905683407462577466209 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP1 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (8517243023806027069121483096365118320487250625) (12901786438494830784387433447166900370338536831681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12901786438494830784387433447166900370338536831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12901786438494830784387433447166900370338536831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8517243023806027069121483096365118320487250625 : Int) * 12901786438494830784387433447166900370338536831681 = (8517243023806027069121483096365118320487250625 : Int) * 12901786438494830784387433447166900370338536831681 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP1 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 1 q11EdgeS000G016082E0LogP1 q11EdgeS000G016082E0LogP2 q11EdgeS000G016082E0LogP1_exact hBridge19
theorem q11EdgeS000G016082E0LogP3_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082E0LogP3 := by
  have hBridge1 : q11EdgeS000G016082E0LogP3 = N3.frac (786047080170373012041546799245779546999234699138334412898269209390625) (46342000034538907816712254578952741253670894613590426377724314419698167329) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP2 = N3.frac (8517243023806027069121483096365118320487250625) (12901786438494830784387433447166900370338536831681) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (12901786438494830784387433447166900370338536831681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46342000034538907816712254578952741253670894613590426377724314419698167329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8517243023806027069121483096365118320487250625 : Int) * (92288910622057009245025 : Int) * (46342000034538907816712254578952741253670894613590426377724314419698167329 : Int) = (786047080170373012041546799245779546999234699138334412898269209390625 : Int) * 12901786438494830784387433447166900370338536831681 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP2 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (786047080170373012041546799245779546999234699138334412898269209390625) (46342000034538907816712254578952741253670894613590426377724314419698167329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46342000034538907816712254578952741253670894613590426377724314419698167329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46342000034538907816712254578952741253670894613590426377724314419698167329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786047080170373012041546799245779546999234699138334412898269209390625 : Int) * 46342000034538907816712254578952741253670894613590426377724314419698167329 = (786047080170373012041546799245779546999234699138334412898269209390625 : Int) * 46342000034538907816712254578952741253670894613590426377724314419698167329 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP2 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 2 q11EdgeS000G016082E0LogP2 q11EdgeS000G016082E0LogP3 q11EdgeS000G016082E0LogP2_exact hBridge19
theorem q11EdgeS000G016082E0LogP4_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082E0LogP4 := by
  have hBridge1 : q11EdgeS000G016082E0LogP4 = N3.frac (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625) (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP3 = N3.frac (786047080170373012041546799245779546999234699138334412898269209390625) (46342000034538907816712254578952741253670894613590426377724314419698167329) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (46342000034538907816712254578952741253670894613590426377724314419698167329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (786047080170373012041546799245779546999234699138334412898269209390625 : Int) * (92288910622057009245025 : Int) * (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 : Int) = (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625 : Int) * 46342000034538907816712254578952741253670894613590426377724314419698167329 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP3 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625) (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625 : Int) * 166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 = (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625 : Int) * 166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP3 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 3 q11EdgeS000G016082E0LogP3 q11EdgeS000G016082E0LogP4 q11EdgeS000G016082E0LogP3_exact hBridge19
theorem q11EdgeS000G016082E0LogP5_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082E0LogP5 := by
  have hBridge1 : q11EdgeS000G016082E0LogP5 = N3.frac (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625) (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP4 = N3.frac (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625) (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72543428726572435391297860920013049440686226582570817920365870506861300659475313171562890625 : Int) * (92288910622057009245025 : Int) * (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 : Int) = (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625 : Int) * 166456093304529130050474239477748492090030768381683473516822698032696398013860980430344609725285761 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP4 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625) (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625 : Int) * 597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 = (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625 : Int) * 597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP4 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 4 q11EdgeS000G016082E0LogP4 q11EdgeS000G016082E0LogP5 q11EdgeS000G016082E0LogP4_exact hBridge19
theorem q11EdgeS000G016082E0LogP6_exact : (q11EdgeS000G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082E0LogP6 := by
  have hBridge1 : q11EdgeS000G016082E0LogP6 = N3.frac (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625) (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241) := rfl
  have hBridge2 : q11EdgeS000G016082E0LogP5 = N3.frac (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625) (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049) := rfl
  have hBridge3 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hInt4 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge8 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge10 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge9.trans hBridge8
  have hInt11 : (597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6694954009964206412339584674724504492411105651287080238333470184900185213162359911538813187159122957443837900390625 : Int) * (92288910622057009245025 : Int) * (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 : Int) = (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625 : Int) * 597894587578341060680163711530573355664282144052575281275147467380967211736916866200177421148209891237054491393881846350049 * 3591905683407462577466209 := rfl
  have hBridge15 : (q11EdgeS000G016082E0LogP5 * (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625) (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625 : Int) * 2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 = (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625 : Int) * 2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 := rfl
  have hBridge19 : (q11EdgeS000G016082E0LogP5 * (q11EdgeS000G016082E0LogY ^ 2)) = q11EdgeS000G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0LogY ^ 2) 5 q11EdgeS000G016082E0LogP5 q11EdgeS000G016082E0LogP6 q11EdgeS000G016082E0LogP5_exact hBridge19
def q11EdgeS000G016082E0LogPositive : QI := ⟨((1930817665151 : Rat) / 1099511627776), ((1930817665361 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082E0LogPositive_exact : logPos q11EdgeS000G016082E0LogArgument q11EdgeS000G016082E0LogK = q11EdgeS000G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082E0LogArgument q11EdgeS000G016082E0LogK q11EdgeS000G016082E0LogDown q11EdgeS000G016082E0LogUp q11EdgeS000G016082E0LogY q11EdgeS000G016082E0LogH0 q11EdgeS000G016082E0LogP6 q11EdgeS000G016082E0LogPositive
    q11EdgeS000G016082E0LogDown_exact q11EdgeS000G016082E0LogUp_exact q11EdgeS000G016082E0LogY_exact q11EdgeS000G016082E0LogH0_exact q11EdgeS000G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0LogDown = N3.frac (795720728271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082E0LogUp = N3.frac (49732545517) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G016082E0LogY = N3.frac (-303790899505) (1895232356047) := rfl
  have hBridge7 : q11EdgeS000G016082E0LogH0 = N3.frac (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732) (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957) := rfl
  have hBridge8 : q11EdgeS000G016082E0LogP6 = N3.frac (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625) (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795720728271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795720728270 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895232356047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895232356046 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303790899505 : Int) * 1 < (0 : Int) * 1895232356047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303790899504 rfl
  have hBridge16 : q11EdgeS000G016082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082E0LogY) = N3.frac (303790899505) (1895232356047) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303790899505) (1895232356047))
  have hInt18 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303790899505 : Int) * (417945313839882545296527894483932593693520634794837824759848646355728907659353161617968549637678646984531180337095659900532732 : Int) * (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) = (-126967982835317443979181116018597610407942323934602383914391980884063525067765981094388306865230638007562083095325659640414397482975097660 : Int) * 1895232356047 * 414340949191790355051353452090687335475347525828434669923677194895010277733683388276722952855709454627278762535960119520583957 := rfl
  have hBridge22 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0) = N3.frac (-126967982835317443979181116018597610407942323934602383914391980884063525067765981094388306865230638007562083095325659640414397482975097660) (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-126967982835317443979181116018597610407942323934602383914391980884063525067765981094388306865230638007562083095325659640414397482975097660 : Int) * (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) = (-253935965670634887958362232037195220815884647869204767828783961768127050135531962188776613730461276015124166190651319280828794965950195320 : Int) * 1 * 785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) = N3.frac (-253935965670634887958362232037195220815884647869204767828783961768127050135531962188776613730461276015124166190651319280828794965950195320) (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4070164936270433141006142890587750548625695203445990154757359747447196923884663833629499234967231605968016677374251421806918862001306456728969636870205162525327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303790899505 : Int) * (617870012244368817281152363693091481139594110932812025354005475489278995328216558564586411544987410237227121198151547914258500683837890625 : Int) * (4070164936270433141006142890587750548625695203445990154757359747447196923884663833629499234967231605968016677374251421806918862001306456728969636870205162525327 : Int) = (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 1895232356047 * 2147580967201204133277094756567002750699685750913332826439162536440231756296573559070010029783884258763770344374784521471785166954026271321282994241 := rfl
  have hBridge32 : ((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) = N3.frac (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625) (4070164936270433141006142890587750548625695203445990154757359747447196923884663833629499234967231605968016677374251421806918862001306456728969636870205162525327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895232356047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303790899505 : Int) * (-303790899505 : Int) * (3591905683407462577466209 : Int) = (92288910622057009245025 : Int) * 1895232356047 * 1895232356047 := rfl
  have hBridge37 : (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) = N3.frac (92288910622057009245025) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082E0LogY ^ 2) = (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogY) := pow_two q11EdgeS000G016082E0LogY
  have hBridge39 : (q11EdgeS000G016082E0LogY ^ 2) = N3.frac (92288910622057009245025) (3591905683407462577466209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3591905683407462577466209 - (92288910622057009245025 : Int) * 1) * (3591905683407462577466209 : Int) = (3499616772785405568221184 : Int) * 1 * 3591905683407462577466209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2)) = N3.frac (3499616772785405568221184) (3591905683407462577466209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4070164936270433141006142890587750548625695203445990154757359747447196923884663833629499234967231605968016677374251421806918862001306456728969636870205162525327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3591905683407462577466209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3965587833994142354680325589626562975950161533261318648988772463797222339826028503360492773363047117704371389766650327779260408248250283396720337422368743882752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3499616772785405568221184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 3591905683407462577466209 * (3965587833994142354680325589626562975950161533261318648988772463797222339826028503360492773363047117704371389766650327779260408248250283396720337422368743882752 : Int) = (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 4070164936270433141006142890587750548625695203445990154757359747447196923884663833629499234967231605968016677374251421806918862001306456728969636870205162525327 * (3499616772785405568221184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))) = N3.frac (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625) (3965587833994142354680325589626562975950161533261318648988772463797222339826028503360492773363047117704371389766650327779260408248250283396720337422368743882752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3965587833994142354680325589626562975950161533261318648988772463797222339826028503360492773363047117704371389766650327779260408248250283396720337422368743882752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * (1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 : Int) = (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 1 * 3965587833994142354680325589626562975950161533261318648988772463797222339826028503360492773363047117704371389766650327779260408248250283396720337422368743882752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2)))) = N3.frac (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625) (1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G016082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G016082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49732545517 : Int) * 1099511627776 - (795720728271 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795720728271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795720728271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795720728271 : Int) = (1 : Int) * 1099511627776 * (795720728271 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) / q11EdgeS000G016082E0LogDown) = N3.frac (1) (795720728271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-253935965670634887958362232037195220815884647869204767828783961768127050135531962188776613730461276015124166190651319280828794965950195320 : Int) * 1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 - (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979) * (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) = (-21159013450823084730886763235783148814879062704506150301864549022672028758883019955866114709702447559325062256603262380347955989440110249637780353024834792037265 : Int) * 785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 * 1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) = N3.frac (-21159013450823084730886763235783148814879062704506150301864549022672028758883019955866114709702447559325062256603262380347955989440110249637780353024834792037265) (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21159013450823084730886763235783148814879062704506150301864549022672028758883019955866114709702447559325062256603262380347955989440110249637780353024834792037265 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408) * (31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000 : Int) = (54790220191846845617526040254019765412274591772588101872549427404046662312146769952545744989444364241852592506156681867181153929074630737625120694344453723294182845362630430779 : Int) * 65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogK : Rat) * L2.lo)) = N3.frac (54790220191846845617526040254019765412274591772588101872549427404046662312146769952545744989444364241852592506156681867181153929074630737625120694344453723294182845362630430779) (31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-253935965670634887958362232037195220815884647869204767828783961768127050135531962188776613730461276015124166190651319280828794965950195320 : Int) * 1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 + (187703286796882166872814265049281164809650037430879719801374189453583295974661601033771217601551842129867672585768112084180696537835770408570556640625 : Int) * 785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979) * (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) = (-21159013438434667802292540222177407321626505827069247831426487515781332254946522421538449041473547197622640676031995989687260591884184278140619506059178053756015 : Int) * 785272373343507155074067250681980096720567576061936424985469499750754329473488591575239541149009136528950975357274333880228048938380137979 * 1982793916997071177340162794813281487975080766630659324494386231898611169913014251680246386681523558852185694883325163889630204124125141698360168711184371941376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) = N3.frac (-21159013438434667802292540222177407321626505827069247831426487515781332254946522421538449041473547197622640676031995989687260591884184278140619506059178053756015) (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795720728271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21159013438434667802292540222177407321626505827069247831426487515781332254946522421538449041473547197622640676031995989687260591884184278140619506059178053756015 : Int) * 795720728271 + (1 : Int) * 65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408) * (9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344 : Int) = (-3022716205478919671001486122301858317502531621795524313673519081704402571294148749756060409266829772886691982711041017445598049643220398260764270467910364565081 : Int) * 65432199260903348852225372228838289103177665298811757708314745652654168607129470305448130760490277442122127931149730408357796736096129676045885567469084274065408 * 795720728271 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) / q11EdgeS000G016082E0LogDown)) = N3.frac (-3022716205478919671001486122301858317502531621795524313673519081704402571294148749756060409266829772886691982711041017445598049643220398260764270467910364565081) (9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3022716205478919671001486122301858317502531621795524313673519081704402571294148749756060409266829772886691982711041017445598049643220398260764270467910364565081 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344) * (4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000 : Int) = (7827174313970473358601067907350465891211407671907334872087766458367546081147340082717137237736787449875164771037710992382446517290233656590972693602944131839185292327086474963 : Int) * 9347457037271906978889338889834041300453952185544536815473535093236309801018495757921161537212896777446018275878532915479685248013732810863697938209869182009344 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) / q11EdgeS000G016082E0LogDown)) + ((q11EdgeS000G016082E0LogK : Rat) * L2.hi)) = N3.frac (7827174313970473358601067907350465891211407671907334872087766458367546081147340082717137237736787449875164771037710992382446517290233656590972693602944131839185292327086474963) (4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930817665151 : Int) * 31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000 ≤ (54790220191846845617526040254019765412274591772588101872549427404046662312146769952545744989444364241852592506156681867181153929074630737625120694344453723294182845362630430779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7931966633810747432545658664184731116288476674241659076477329001632533727751771018142365584134353257128756577696386870632831975481307877724462989015327712441077946930381717504 rfl
  have hInt115 : (54790220191846845617526040254019765412274591772588101872549427404046662312146769952545744989444364241852592506156681867181153929074630737625120694344453723294182845362630430779 : Int) * 1099511627776 < ((1930817665151 : Int)+1) * 31200503950549768854248701204699654151524384164243582586438534571005901626171813156818452244038714142857612577032914356402300231979431951544707092031995904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23268537316739021421703042540514923035235907490001923509961205569373367898420042138676086659904360885728855999336527485769468256498124073820244103016668191558922053069618282495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogK : Rat) * L2.lo))) = N3.frac (1930817665151) 1099511627776 := root129_rdn_cert (1930817665151 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930817665361 : Int)-1) * 4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000 < (7827174313970473358601067907350465891211407671907334872087766458367546081147340082717137237736787449875164771037710992382446517290233656590972693602944131839185292327086474963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3605319024113462612766751808429508005375608998920029385940252426303429514350688205690460567920563272731831986112634720145048925643835498789977512723671508233253102081999372287 rfl
  have hInt119 : (7827174313970473358601067907350465891211407671907334872087766458367546081147340082717137237736787449875164771037710992382446517290233656590972693602944131839185292327086474963 : Int) * 1099511627776 ≤ (1930817665361 : Int) * 4457214850078538407749814457814236307360626309177654655205504938715128803738830450974064606291244877551087511004702050914614318854204564506386727433142272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 851895825965075794983062649384728301985017310257625269265252512411699289388142245283604038370681604819255524892067330769565393210369065716409214709470763766746897918000627712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) / q11EdgeS000G016082E0LogDown)) + ((q11EdgeS000G016082E0LogK : Rat) * L2.hi))) = N3.frac (1930817665361) 1099511627776 := root129_rup_cert (1930817665361 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082E0LogPositive.lo = N3.frac (1930817665151) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082E0LogPositive.hi = N3.frac (1930817665361) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930817665151 : Int) * 1099511627776 = (1930817665151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogK : Rat) * L2.lo))) = q11EdgeS000G016082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930817665361 : Int) * 1099511627776 = (1930817665361 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082E0LogY * q11EdgeS000G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082E0LogY) * q11EdgeS000G016082E0LogP6) / ((1 : Rat) - (q11EdgeS000G016082E0LogY ^ 2))))) + ((q11EdgeS000G016082E0LogUp - q11EdgeS000G016082E0LogDown) / q11EdgeS000G016082E0LogDown)) + ((q11EdgeS000G016082E0LogK : Rat) * L2.hi))) = q11EdgeS000G016082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082E0LogValue : QI := ⟨((1930817665151 : Rat) / 1099511627776), ((1930817665361 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082E0LogValue_exact : logI q11EdgeS000G016082E0LogArgument = q11EdgeS000G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082E0LogArgument q11EdgeS000G016082E0LogK q11EdgeS000G016082E0LogPositive q11EdgeS000G016082E0LogValue q11EdgeS000G016082E0LogK_exact q11EdgeS000G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0LogArgument = N3.frac (144787128638141556599293112120726480013639521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (144787128638141556599293112120726480013639521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144787128638141556599293112120726480013639520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082E0LogPositive.lo = N3.frac (1930817665151) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082E0LogPositive.hi = N3.frac (1930817665361) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082E0LogValue.lo = N3.frac (1930817665151) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082E0LogValue.hi = N3.frac (1930817665361) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930817665151 : Int) * 1099511627776 = (1930817665151 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082E0LogPositive.lo = q11EdgeS000G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930817665361 : Int) * 1099511627776 = (1930817665361 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082E0LogPositive.hi = q11EdgeS000G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082E0AtanMagnitude : Rat := ((12031879708750505478961 : Rat) / 144911394650000000000)
def q11EdgeS000G016082E0AtanReduced : Rat := ((144911394650000000000 : Rat) / 12031879708750505478961)
def q11EdgeS000G016082E0AtanRatio : Rat := ((144911394650000000000 : Rat) / 12031879708750505478961)
def q11EdgeS000G016082E0AtanDown : Rat := ((13242466453 : Rat) / 1099511627776)
def q11EdgeS000G016082E0AtanUp : Rat := ((6621233227 : Rat) / 549755813888)
def q11EdgeS000G016082E0AtanIndex : Nat := 0
theorem q11EdgeS000G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082E0AtanArgument = q11EdgeS000G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082E0AtanArgument = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (12031879708750505478961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031879708750505478961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082E0AtanMagnitude = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031879708750505478961 : Int) * 144911394650000000000 = (12031879708750505478961 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082E0AtanArgument = q11EdgeS000G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082E0AtanMagnitude = q11EdgeS000G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G016082E0AtanMagnitude = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (12031879708750505478961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11886968314100505478960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (12031879708750505478961 : Int) = (144911394650000000000 : Int) * 1 * (12031879708750505478961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082E0AtanMagnitude) = N3.frac (144911394650000000000) (12031879708750505478961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082E0AtanReduced = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hInt14 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 12031879708750505478961 = (144911394650000000000 : Int) * 12031879708750505478961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082E0AtanMagnitude) = q11EdgeS000G016082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082E0AtanIndex_exact : atIdx q11EdgeS000G016082E0AtanReduced = q11EdgeS000G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G016082E0AtanReduced = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031879708750505478961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031879708750505478960 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 12031879708750505478961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10872588551550505478960 rfl
  have hBridge13 : q11EdgeS000G016082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082E0AtanIndex]
theorem q11EdgeS000G016082E0AtanRatio_exact : (q11EdgeS000G016082E0AtanReduced - (q11EdgeS000G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082E0AtanReduced * ((q11EdgeS000G016082E0AtanIndex : Rat) / 4)) = q11EdgeS000G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G016082E0AtanReduced = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 12031879708750505478961) * (12031879708750505478961 : Int) = (144911394650000000000 : Int) * 12031879708750505478961 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082E0AtanReduced - ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (12031879708750505478961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031879708750505478961 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082E0AtanReduced * ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082E0AtanReduced * ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (12031879708750505478961 : Int) = (144911394650000000000 : Int) * 12031879708750505478961 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082E0AtanReduced - ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082E0AtanReduced * ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (12031879708750505478961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082E0AtanRatio = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hInt35 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031879708750505478961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 12031879708750505478961 = (144911394650000000000 : Int) * 12031879708750505478961 := rfl
  have hBridge38 : ((q11EdgeS000G016082E0AtanReduced - ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082E0AtanReduced * ((q11EdgeS000G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082E0AtanDown_exact : rdn q11EdgeS000G016082E0AtanRatio = q11EdgeS000G016082E0AtanDown := by
  have hBridge1 : q11EdgeS000G016082E0AtanRatio = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hInt2 : 0 < (12031879708750505478961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13242466453 : Int) * 12031879708750505478961 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5251858446466260204667 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((13242466453 : Int)+1) * 12031879708750505478961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6780021262284245274293 rfl
  have hBridge5 : (rdn q11EdgeS000G016082E0AtanRatio) = N3.frac (13242466453) 1099511627776 := root129_rdn_cert (13242466453 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13242466453 : Int) * 1099511627776 = (13242466453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082E0AtanRatio) = q11EdgeS000G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082E0AtanUp_exact : rup q11EdgeS000G016082E0AtanRatio = q11EdgeS000G016082E0AtanUp := by
  have hBridge1 : q11EdgeS000G016082E0AtanRatio = N3.frac (144911394650000000000) (12031879708750505478961) := rfl
  have hInt2 : 0 < (12031879708750505478961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13242466454 : Int)-1) * 12031879708750505478961 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5251858446466260204666 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (13242466454 : Int) * 12031879708750505478961 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6780021262284245274294 rfl
  have hBridge5 : (rup q11EdgeS000G016082E0AtanRatio) = N3.frac (13242466454) 1099511627776 := root129_rup_cert (13242466454 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082E0AtanUp = N3.frac (6621233227) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13242466454 : Int) * 549755813888 = (6621233227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082E0AtanRatio) = q11EdgeS000G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082E0AtanH0 : Rat := ((8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082E0AtanH1 : Rat := ((2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082E0AtanH2 : Rat := ((1224298165073135539797010321981506852852452158649507752359868106390121633613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082E0AtanH3 : Rat := ((144672339974695739442598287745213193982852264598159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082E0AtanH4 : Rat := ((13296605749501091448157055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082E0AtanP1 : Rat := ((175362917758830401209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082E0AtanP2 : Rat := ((30752152924890314904404711105011908661681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082E0AtanP3 : Rat := ((5392787264274516068720026789144961031775870663943255474372329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082E0AtanP4 : Rat := ((945694909515839949958332894803739645883645195646970536147504119151233032517745761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082E0AtanP5 : Rat := ((165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082E0AtanP6 : Rat := ((29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082E0AtanH6_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 6 0 = q11EdgeS000G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082E0AtanH5_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 5 1 = q11EdgeS000G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-175362917758830401209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH6)) = q11EdgeS000G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 5 0 q11EdgeS000G016082E0AtanH6 q11EdgeS000G016082E0AtanH5 q11EdgeS000G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e1300278c43bf56 : q11EdgeS000G016082E0AtanH4 = N3.frac (13296605749501091448157055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanH4_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 4 2 = q11EdgeS000G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH4 = N3.frac (13296605749501091448157055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e1300278c43bf56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-175362917758830401209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-175362917758830401209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH5) = N3.frac (-175362917758830401209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-175362917758830401209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296605749501091448157055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH5)) = N3.frac (13296605749501091448157055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296605749501091448157055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296605749501091448157055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH5)) = q11EdgeS000G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 4 1 q11EdgeS000G016082E0AtanH5 q11EdgeS000G016082E0AtanH4 q11EdgeS000G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_067424ad5dc248ab : q11EdgeS000G016082E0AtanH3 = N3.frac (144672339974695739442598287745213193982852264598159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanH3_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 3 3 = q11EdgeS000G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH3 = N3.frac (144672339974695739442598287745213193982852264598159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_067424ad5dc248ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH4 = N3.frac (13296605749501091448157055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e1300278c43bf56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-175362917758830401209 : Int) * (13296605749501091448157055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2331731580521351366644384814117851869293879495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH4) = N3.frac (-2331731580521351366644384814117851869293879495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2331731580521351366644384814117851869293879495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144672339974695739442598287745213193982852264598159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH4)) = N3.frac (144672339974695739442598287745213193982852264598159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144672339974695739442598287745213193982852264598159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144672339974695739442598287745213193982852264598159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH4)) = q11EdgeS000G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 3 2 q11EdgeS000G016082E0AtanH4 q11EdgeS000G016082E0AtanH3 q11EdgeS000G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82df87afc2db3c9e : q11EdgeS000G016082E0AtanH2 = N3.frac (1224298165073135539797010321981506852852452158649507752359868106390121633613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanH2_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 2 4 = q11EdgeS000G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH2 = N3.frac (1224298165073135539797010321981506852852452158649507752359868106390121633613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82df87afc2db3c9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH3 = N3.frac (144672339974695739442598287745213193982852264598159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_067424ad5dc248ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-175362917758830401209 : Int) * (144672339974695739442598287745213193982852264598159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-25370163656960120842969206667135723198836377059237123680998221132774231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH3) = N3.frac (-25370163656960120842969206667135723198836377059237123680998221132774231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-25370163656960120842969206667135723198836377059237123680998221132774231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224298165073135539797010321981506852852452158649507752359868106390121633613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH3)) = N3.frac (1224298165073135539797010321981506852852452158649507752359868106390121633613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224298165073135539797010321981506852852452158649507752359868106390121633613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224298165073135539797010321981506852852452158649507752359868106390121633613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH3)) = q11EdgeS000G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 2 3 q11EdgeS000G016082E0AtanH3 q11EdgeS000G016082E0AtanH2 q11EdgeS000G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7dca8acd2ae36004 : q11EdgeS000G016082E0AtanH1 = N3.frac (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanH1_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 1 5 = q11EdgeS000G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH1 = N3.frac (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dca8acd2ae36004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH2 = N3.frac (1224298165073135539797010321981506852852452158649507752359868106390121633613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82df87afc2db3c9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-175362917758830401209 : Int) * (1224298165073135539797010321981506852852452158649507752359868106390121633613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-214696498434007234397063270433588390819636898172133657695424192205432601377520025029863290238117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH2) = N3.frac (-214696498434007234397063270433588390819636898172133657695424192205432601377520025029863290238117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-214696498434007234397063270433588390819636898172133657695424192205432601377520025029863290238117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH2)) = N3.frac (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH2)) = q11EdgeS000G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 1 4 q11EdgeS000G016082E0AtanH2 q11EdgeS000G016082E0AtanH1 q11EdgeS000G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7050b54b1ecab352 : q11EdgeS000G016082E0AtanH0 = N3.frac (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanH0_exact : hsum (-q11EdgeS000G016082E0AtanDown ^ 2) 0 6 = q11EdgeS000G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge8 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (-175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E0AtanH0 = N3.frac (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7050b54b1ecab352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E0AtanH1 = N3.frac (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dca8acd2ae36004
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-175362917758830401209 : Int) * (2466850329990217137931853007355399103975304086423761815631137632842458350675262315251491347121507163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-432594071541418084400151606406920952644606350679190076831012879870158955308364124675456829985094468211879638772057360067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH1) = N3.frac (-432594071541418084400151606406920952644606350679190076831012879870158955308364124675456829985094468211879638772057360067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-432594071541418084400151606406920952644606350679190076831012879870158955308364124675456829985094468211879638772057360067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH1)) = N3.frac (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082E0AtanDown ^ 2)) * q11EdgeS000G016082E0AtanH1)) = q11EdgeS000G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E0AtanDown ^ 2) 0 5 q11EdgeS000G016082E0AtanH1 q11EdgeS000G016082E0AtanH0 q11EdgeS000G016082E0AtanH1_exact hBridge33
theorem q11EdgeS000G016082E0AtanP0_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38ecd3191780d356 : q11EdgeS000G016082E0AtanP1 = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP1_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP1 = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38ecd3191780d356
  have hBridge2 : q11EdgeS000G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP0 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175362917758830401209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (175362917758830401209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP0 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 0 q11EdgeS000G016082E0AtanP0 q11EdgeS000G016082E0AtanP1 q11EdgeS000G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e1edc0ced01af3c : q11EdgeS000G016082E0AtanP2 = N3.frac (30752152924890314904404711105011908661681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP2_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP2 = N3.frac (30752152924890314904404711105011908661681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e1edc0ced01af3c
  have hBridge2 : q11EdgeS000G016082E0AtanP1 = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38ecd3191780d356
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175362917758830401209 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30752152924890314904404711105011908661681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP1 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (30752152924890314904404711105011908661681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30752152924890314904404711105011908661681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30752152924890314904404711105011908661681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP1 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 1 q11EdgeS000G016082E0AtanP1 q11EdgeS000G016082E0AtanP2 q11EdgeS000G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46971e54ee933899 : q11EdgeS000G016082E0AtanP3 = N3.frac (5392787264274516068720026789144961031775870663943255474372329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP3_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP3 = N3.frac (5392787264274516068720026789144961031775870663943255474372329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46971e54ee933899
  have hBridge2 : q11EdgeS000G016082E0AtanP2 = N3.frac (30752152924890314904404711105011908661681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e1edc0ced01af3c
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30752152924890314904404711105011908661681 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5392787264274516068720026789144961031775870663943255474372329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP2 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (5392787264274516068720026789144961031775870663943255474372329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5392787264274516068720026789144961031775870663943255474372329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5392787264274516068720026789144961031775870663943255474372329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP2 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 2 q11EdgeS000G016082E0AtanP2 q11EdgeS000G016082E0AtanP3 q11EdgeS000G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_897976313aca4db5 : q11EdgeS000G016082E0AtanP4 = N3.frac (945694909515839949958332894803739645883645195646970536147504119151233032517745761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP4_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP4 = N3.frac (945694909515839949958332894803739645883645195646970536147504119151233032517745761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_897976313aca4db5
  have hBridge2 : q11EdgeS000G016082E0AtanP3 = N3.frac (5392787264274516068720026789144961031775870663943255474372329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46971e54ee933899
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5392787264274516068720026789144961031775870663943255474372329 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (945694909515839949958332894803739645883645195646970536147504119151233032517745761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP3 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (945694909515839949958332894803739645883645195646970536147504119151233032517745761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (945694909515839949958332894803739645883645195646970536147504119151233032517745761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (945694909515839949958332894803739645883645195646970536147504119151233032517745761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP3 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 3 q11EdgeS000G016082E0AtanP3 q11EdgeS000G016082E0AtanP4 q11EdgeS000G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_057c25fc150ce15c : q11EdgeS000G016082E0AtanP5 = N3.frac (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP5_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP5 = N3.frac (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_057c25fc150ce15c
  have hBridge2 : q11EdgeS000G016082E0AtanP4 = N3.frac (945694909515839949958332894803739645883645195646970536147504119151233032517745761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_897976313aca4db5
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (945694909515839949958332894803739645883645195646970536147504119151233032517745761 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP4 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP4 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 4 q11EdgeS000G016082E0AtanP4 q11EdgeS000G016082E0AtanP5 q11EdgeS000G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa12e4e34534796c : q11EdgeS000G016082E0AtanP6 = N3.frac (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanP6_exact : (q11EdgeS000G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G016082E0AtanP6 = N3.frac (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa12e4e34534796c
  have hBridge2 : q11EdgeS000G016082E0AtanP5 = N3.frac (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_057c25fc150ce15c
  have hBridge3 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242466453 : Int) * (13242466453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175362917758830401209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E0AtanDown ^ 2) = (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanDown) := pow_two q11EdgeS000G016082E0AtanDown
  have hBridge10 : (q11EdgeS000G016082E0AtanDown ^ 2) = N3.frac (175362917758830401209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165839818642370798939041066057350160207407210901154524576076216874088176668578053525839596231889025049 : Int) * (175362917758830401209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E0AtanP5 * (q11EdgeS000G016082E0AtanDown ^ 2)) = N3.frac (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E0AtanP5 * (q11EdgeS000G016082E0AtanDown ^ 2)) = q11EdgeS000G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E0AtanDown ^ 2) 5 q11EdgeS000G016082E0AtanP5 q11EdgeS000G016082E0AtanP6 q11EdgeS000G016082E0AtanP5_exact hBridge19
def q11EdgeS000G016082E0AtanSeries : QI := ⟨((1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Rat) / (45045 * 2 ^ 520)), ((1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082E0AtanShifted : QI := ⟨((1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Rat) / (45045 * 2 ^ 520)), ((1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082E0AtanPositive : QI := ⟨((4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082E0AtanValue : QI := ⟨((428466749993 : Rat) / 274877906944), ((856933499987 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_976170e4a150bc3b : q11EdgeS000G016082E0AtanSeries.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e283696b60eb5ea : q11EdgeS000G016082E0AtanSeries.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanSeries_exact : atser q11EdgeS000G016082E0AtanRatio = q11EdgeS000G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082E0AtanRatio q11EdgeS000G016082E0AtanDown q11EdgeS000G016082E0AtanUp q11EdgeS000G016082E0AtanH0 q11EdgeS000G016082E0AtanP6 q11EdgeS000G016082E0AtanSeries
    q11EdgeS000G016082E0AtanDown_exact q11EdgeS000G016082E0AtanUp_exact q11EdgeS000G016082E0AtanH0_exact q11EdgeS000G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0AtanDown = N3.frac (13242466453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082E0AtanUp = N3.frac (6621233227) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082E0AtanH0 = N3.frac (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7050b54b1ecab352
  have hBridge7 : q11EdgeS000G016082E0AtanP6 = N3.frac (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa12e4e34534796c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13242466453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13242466453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13242466453 : Int) * (8947063233499596845073359779384029223599785965802580281881403657533473851333046375267045692285692491457192611246798007187773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (118481184722488117009908605202492487997491801550120874603653771659438528200830575954767101496511443709995862239995193113851336824279169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) = N3.frac (118481184722488117009908605202492487997491801550120874603653771659438528200830575954767101496511443709995862239995193113851336824279169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13242466453 : Int) * (29082154477721419214388777572465017074414347384047896599171680130734290669340416645933723849871405710101621410896520884241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) = N3.frac (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat)) = N3.frac (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((118481184722488117009908605202492487997491801550120874603653771659438528200830575954767101496511443709995862239995193113851336824279169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) - ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat))) = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((118481184722488117009908605202492487997491801550120874603653771659438528200830575954767101496511443709995862239995193113851336824279169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (385119455052189629826093001903046765124004199855142578059743761718895498445491383070820116943288098479973364754703706463975338867173 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1862054523544100955656139201920975526988328784909723374901194108240659650693257614438757429023985480005283109118466261708566725266145217976984656148830616575117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) + ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat))) = N3.frac (1862054523544100955656139201920975526988328784909723374901194108240659650693257614438757429023985480005283109118466261708566725266145217976984656148830616575117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6621233227 : Int) * 1099511627776 - (13242466453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082E0AtanUp - q11EdgeS000G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1862054523544100955656139201920975526988328784909723374901194108240659650693257614438757429023985480005283109118466261708566725266145217976984656148830616575117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) + ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G016082E0AtanUp - q11EdgeS000G016082E0AtanDown)) = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082E0AtanSeries.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_976170e4a150bc3b
  have hBridge52 : q11EdgeS000G016082E0AtanSeries.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e283696b60eb5ea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) - ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat))) = q11EdgeS000G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanH0) + ((q11EdgeS000G016082E0AtanDown * q11EdgeS000G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G016082E0AtanUp - q11EdgeS000G016082E0AtanDown)) = q11EdgeS000G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af3939ef0829aed9 : q11EdgeS000G016082E0AtanShifted.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96a7c36ac173252e : q11EdgeS000G016082E0AtanShifted.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanShifted_exact : atanS q11EdgeS000G016082E0AtanReduced = q11EdgeS000G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082E0AtanReduced q11EdgeS000G016082E0AtanRatio q11EdgeS000G016082E0AtanIndex q11EdgeS000G016082E0AtanSeries q11EdgeS000G016082E0AtanShifted
    q11EdgeS000G016082E0AtanIndex_exact q11EdgeS000G016082E0AtanRatio_exact q11EdgeS000G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0AtanSeries.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_976170e4a150bc3b
  have hBridge5 : q11EdgeS000G016082E0AtanSeries.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e283696b60eb5ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082E0AtanSeries.lo) = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082E0AtanSeries.hi) = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082E0AtanShifted.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3939ef0829aed9
  have hBridge17 : q11EdgeS000G016082E0AtanShifted.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96a7c36ac173252e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082E0AtanSeries.lo) = q11EdgeS000G016082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082E0AtanSeries.hi) = q11EdgeS000G016082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5a84b803cc278ca1 : q11EdgeS000G016082E0AtanPositive.lo = N3.frac (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8a515706f855296 : q11EdgeS000G016082E0AtanPositive.hi = N3.frac (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E0AtanPositive_exact : atanP q11EdgeS000G016082E0AtanMagnitude = q11EdgeS000G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082E0AtanMagnitude q11EdgeS000G016082E0AtanReduced q11EdgeS000G016082E0AtanShifted q11EdgeS000G016082E0AtanPositive
    q11EdgeS000G016082E0AtanReduced_exact q11EdgeS000G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0AtanMagnitude = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (12031879708750505478961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11886968314100505478960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082E0AtanShifted.lo = N3.frac (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3939ef0829aed9
  have hBridge24 : q11EdgeS000G016082E0AtanShifted.hi = N3.frac (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96a7c36ac173252e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1862054523684720119105123071983559574204361961152168978237537733731110375939582484413893771382304668417778104959360665820930486594470672041458196960452457553037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082E0AtanShifted.hi) = N3.frac (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1862054523544100955656136533043152015314194090085220186787111798891554654555191660414488717078181252749998428335055844722044259050727467880298860799732267066227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082E0AtanShifted.lo) = N3.frac (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082E0AtanPositive.lo = N3.frac (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a84b803cc278ca1
  have hBridge46 : q11EdgeS000G016082E0AtanPositive.hi = N3.frac (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8a515706f855296
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082E0AtanShifted.hi) = q11EdgeS000G016082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082E0AtanShifted.lo) = q11EdgeS000G016082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082E0AtanValue_exact : atanI q11EdgeS000G016082E0AtanArgument = q11EdgeS000G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082E0AtanArgument q11EdgeS000G016082E0AtanMagnitude q11EdgeS000G016082E0AtanPositive q11EdgeS000G016082E0AtanValue
    q11EdgeS000G016082E0AtanMagnitude_exact q11EdgeS000G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0AtanArgument = N3.frac (12031879708750505478961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (12031879708750505478961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031879708750505478961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082E0AtanPositive.lo = N3.frac (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a84b803cc278ca1
  have hBridge10 : q11EdgeS000G016082E0AtanPositive.hi = N3.frac (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8a515706f855296
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713866999972 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1151720506765817866481410600398593319803934482107739699708817350470788073321025604873457290672309130313348962322459085359986524718967816666457288856545408960112748749737951232 rfl
  have hInt13 : (4596758724192375567804875039049955767622528218495610604198453038711539300436481375054232065787720987821715513038938281963769428476420779127016720792809085448245075834856936807 : Int) * 1099511627776 < ((1713866999972 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1797277091887816344213471997473390756428038337172457369136679843047018863859945701620880735504097924863884851408059782612217301703220333935286381648723429439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082E0AtanPositive.lo) = N3.frac (1713866999972) 1099511627776 := root129_rdn_cert (1713866999972 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713866999974 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1151720522978159586921926417038999121307103808328819667382546538122043770924075288526903248122751935500237283189109709604900076892609215103559565908533307065878453218101428223 rfl
  have hInt17 : (4596758724195057665511136646514590965174609654172252110109902093764810473947983161101155455910029565508739275248988728896967728044793817271831493132331223682157610410527812249 : Int) * 1099511627776 ≤ (1713866999974 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1797277075675474623772956180832984954924869010951377401462950655395763166256896017967434778053655119676996530541409158367303749529578935498184104596735531334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082E0AtanPositive.hi) = N3.frac (1713866999974) 1099511627776 := root129_rup_cert (1713866999974 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082E0AtanValue.lo = N3.frac (428466749993) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G016082E0AtanValue.hi = N3.frac (856933499987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713866999972 : Int) * 274877906944 = (428466749993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082E0AtanPositive.lo) = q11EdgeS000G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713866999974 : Int) * 549755813888 = (856933499987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082E0AtanPositive.hi) = q11EdgeS000G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082E0 : EV := ⟨⟨((-272986243143 : Rat) / 1099511627776), ((-272986242889 : Rat) / 1099511627776)⟩, ⟨((1930817665151 : Rat) / 2199023255552), ((1930817665361 : Rat) / 2199023255552)⟩, ⟨((428466749993 : Rat) / 274877906944), ((856933499987 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G016082E0AtU_exact : edge q11EdgeS000G016082E0U q11EdgeS000G016082Y = q11EdgeS000G016082E0 := by
  refine q11Edge082_exact q11EdgeS000G016082E0U q11EdgeS000G016082Y q11EdgeS000G016082E0LogArgument q11EdgeS000G016082E0AtanArgument q11EdgeS000G016082E0LogValue q11EdgeS000G016082E0AtanValue q11EdgeS000G016082E0
    q11EdgeS000G016082E0LogArgument_exact q11EdgeS000G016082E0AtanArgument_exact q11EdgeS000G016082E0LogValue_exact q11EdgeS000G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E0U = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (12031879708750505478961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031879708750505478961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082E0LogValue.lo = N3.frac (1930817665151) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082E0LogValue.hi = N3.frac (1930817665361) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930817665151 : Int) * (2199023255552 : Int) = (1930817665151 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) = N3.frac (1930817665151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930817665361 : Int) * (2199023255552 : Int) = (1930817665361 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) = N3.frac (1930817665361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082E0AtanValue.lo = N3.frac (428466749993) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G016082E0AtanValue.hi = N3.frac (856933499987) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930817665151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268205590401 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268205590401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031879708750505478961 : Int) * (-268205590401 : Int) * (10996877417940278691941203312640000 : Int) = (-3227017400919241247991920289053361 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3227017400919241247991920289053361) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (428466749993 : Int) * (2147827620691460682019766272 : Int) = (97015178597872668339765625 : Int) * 1000160174766304289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.lo) = N3.frac (97015178597872668339765625) (2147827620691460682019766272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3227017400919241247991920289053361 : Int) * 2147827620691460682019766272 + (97015178597872668339765625 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-2730299686498133186092320289053361 : Int) * 10996877417940278691941203312640000 * 2147827620691460682019766272 := rfl
  have hBridge57 : ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.lo)) = N3.frac (-2730299686498133186092320289053361) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930817665361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268205590191 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268205590191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031879708750505478961 : Int) * (-268205590191 : Int) * (10996877417940278691941203312640000 : Int) = (-3227017398392546509154314138471551 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3227017398392546509154314138471551) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (856933499987 : Int) * (4295655241382921364039532544 : Int) = (194030357195971760733671875 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.hi) = N3.frac (194030357195971760733671875) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3227017398392546509154314138471551 : Int) * 4295655241382921364039532544 + (194030357195971760733671875 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-2730299683970858801676114138471551 : Int) * 10996877417940278691941203312640000 * 4295655241382921364039532544 := rfl
  have hBridge77 : ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.hi)) = N3.frac (-2730299683970858801676114138471551) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-272986243143 : Int) * 10996877417940278691941203312640000 ≤ (-2730299686498133186092320289053361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9746040625831116534528297993764864 rfl
  have hInt80 : (-2730299686498133186092320289053361 : Int) * 1099511627776 < ((-272986243143 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250836792109162157412905318875135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.lo))) = N3.frac (-272986243143) 1099511627776 := root129_rdn_cert (-272986243143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-272986242889 : Int)-1) * 10996877417940278691941203312640000 < (-2730299683970858801676114138471551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6303626132991799573992742452199423 rfl
  have hInt84 : (-2730299683970858801676114138471551 : Int) * 1099511627776 ≤ (-272986242889 : Int) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4693251284948479117948460860440576 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.hi))) = N3.frac (-272986242889) 1099511627776 := root129_rup_cert (-272986242889 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082E0.g.lo = N3.frac (-272986243143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-272986243143 : Int) * 1099511627776 = (-272986243143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.lo))) = q11EdgeS000G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082E0.g.hi = N3.frac (-272986242889) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-272986242889 : Int) * 1099511627776 = (-272986242889 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E0AtanValue.hi))) = q11EdgeS000G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082E0.l.lo = N3.frac (1930817665151) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930817665151 : Int) * 2199023255552 = (1930817665151 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.lo) = q11EdgeS000G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082E0.l.hi = N3.frac (1930817665361) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930817665361 : Int) * 2199023255552 = (1930817665361 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E0LogValue.hi) = q11EdgeS000G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082E0.a.lo = N3.frac (428466749993) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428466749993 : Int) * 274877906944 = (428466749993 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G016082E0AtanValue.lo = q11EdgeS000G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082E0.a.hi = N3.frac (856933499987) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856933499987 : Int) * 549755813888 = (856933499987 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G016082E0AtanValue.hi = q11EdgeS000G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082E0_exact : edge (q11EdgeS000G016082X) q11EdgeS000G016082Y = q11EdgeS000G016082E0 := by
  rw [q11EdgeS000G016082E0U_exact]
  exact q11EdgeS000G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
