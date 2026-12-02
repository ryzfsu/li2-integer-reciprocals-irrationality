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
def q11EdgeS000G016082P00U : Rat := ((10781679490292625117711 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082P00LogArgument : Rat := ((116265611943696048608475178354295376605879521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082P00AtanArgument : Rat := ((47081569826605349859 : Rat) / 632800850000000000)
theorem q11EdgeS000G016082P00U_exact : q11EdgeS000G016082X - pinnedEdge 0 = q11EdgeS000G016082P00U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (8 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (10781679490292625117711 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 0) = N3.frac (10781679490292625117711) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P00U = N3.frac (10781679490292625117711) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781679490292625117711 : Int) * 5000800873831521445000 = (10781679490292625117711 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 0) = q11EdgeS000G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P00LogArgument_exact : q11EdgeS000G016082P00U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P00LogArgument := by
  have hBridge1 : q11EdgeS000G016082P00U = N3.frac (10781679490292625117711) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781679490292625117711 : Int) * (10781679490292625117711 : Int) * (25008009379714108465839870883494888025000000 : Int) = (116244612631396640559852678354295376605879521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082P00U * q11EdgeS000G016082P00U) = N3.frac (116244612631396640559852678354295376605879521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00U ^ 2) = (q11EdgeS000G016082P00U * q11EdgeS000G016082P00U) := pow_two q11EdgeS000G016082P00U
  have hBridge8 : (q11EdgeS000G016082P00U ^ 2) = N3.frac (116244612631396640559852678354295376605879521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116244612631396640559852678354295376605879521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P00U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P00LogArgument = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 = (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P00U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P00AtanArgument_exact : q11EdgeS000G016082P00U / q11EdgeS000G016082Y = q11EdgeS000G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P00U = N3.frac (10781679490292625117711) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781679490292625117711 : Int) * 1000160174766304289 * (632800850000000000 : Int) = (47081569826605349859 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P00U / q11EdgeS000G016082Y) = N3.frac (47081569826605349859) (632800850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P00AtanArgument = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hInt10 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47081569826605349859 : Int) * 632800850000000000 = (47081569826605349859 : Int) * 632800850000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P00U / q11EdgeS000G016082Y) = q11EdgeS000G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P00LogK : Int := 2
def q11EdgeS000G016082P00LogDown : Rat := ((1277944500715 : Rat) / 1099511627776)
def q11EdgeS000G016082P00LogUp : Rat := ((319486125179 : Rat) / 274877906944)
def q11EdgeS000G016082P00LogY : Rat := ((178432872939 : Rat) / 2377456128491)
theorem q11EdgeS000G016082P00LogK_exact : logRed q11EdgeS000G016082P00LogArgument = q11EdgeS000G016082P00LogK := by
  have hBridge1 : q11EdgeS000G016082P00LogArgument = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9883804759052689106439614048727573195897119 : Int) * 116265611943696048608475178354295376605879521 + (45951142739711065286843619783693824707985985 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P00LogArgument.num = (116265611943696048608475178354295376605879521 : Int) ∧ q11EdgeS000G016082P00LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-9883804759052689106439614048727573195897119) (45951142739711065286843619783693824707985985) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116265611943696048608475178354295376605879521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116265611943696048608475178354295376605879521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116265611943696048608475178354295376605879521 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116265611943696048608475178354295376605879521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P00LogArgument / pow2z (2 : Int)) = N3.frac (116265611943696048608475178354295376605879521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100032037518856433863359483533979552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100032037518856433863359483533979552099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116265611943696048608475178354295376605879521 : Int) * 3 ≤ (4 : Int) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51331314244337589628012399073032078582361437 rfl
  have hBridge42 : (q11EdgeS000G016082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100032037518856433863359483533979552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100032037518856433863359483533979552099999999 rfl
  have hInt45 : (2 : Int) * 100032037518856433863359483533979552100000000 ≤ (116265611943696048608475178354295376605879521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148732760793375278098706567994927025617638563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116265611943696048608475178354295376605879521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G016082P00LogDown_exact : rdn (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK) = q11EdgeS000G016082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogArgument = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116265611943696048608475178354295376605879521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK) = N3.frac (116265611943696048608475178354295376605879521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277944500715 : Int) * 100032037518856433863359483533979552100000000 ≤ (116265611943696048608475178354295376605879521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46856896007409344231467927987712395353175296 rfl
  have hInt18 : (116265611943696048608475178354295376605879521 : Int) * 1099511627776 < ((1277944500715 : Int)+1) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53175141511447089631891555546267156746824703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK)) = N3.frac (1277944500715) 1099511627776 := root129_rdn_cert (1277944500715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P00LogDown = N3.frac (1277944500715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277944500715 : Int) * 1099511627776 = (1277944500715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK)) = q11EdgeS000G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P00LogUp_exact : rup (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK) = q11EdgeS000G016082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogArgument = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116265611943696048608475178354295376605879521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (116265611943696048608475178354295376605879521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK) = N3.frac (116265611943696048608475178354295376605879521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277944500716 : Int)-1) * 100032037518856433863359483533979552100000000 < (116265611943696048608475178354295376605879521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46856896007409344231467927987712395353175295 rfl
  have hInt18 : (116265611943696048608475178354295376605879521 : Int) * 1099511627776 ≤ (1277944500716 : Int) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53175141511447089631891555546267156746824704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK)) = N3.frac (1277944500716) 1099511627776 := root129_rup_cert (1277944500716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P00LogUp = N3.frac (319486125179) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277944500716 : Int) * 274877906944 = (319486125179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P00LogArgument / pow2z q11EdgeS000G016082P00LogK)) = q11EdgeS000G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P00LogY_exact : logCoordinate q11EdgeS000G016082P00LogDown = q11EdgeS000G016082P00LogY := by
  have hBridge1 : q11EdgeS000G016082P00LogDown = N3.frac (1277944500715) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277944500715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178432872939 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P00LogDown - (1 : Rat)) = N3.frac (178432872939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277944500715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377456128491 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P00LogDown + (1 : Rat)) = N3.frac (2377456128491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178432872939 : Int) * 1099511627776 * (2377456128491 : Int) = (178432872939 : Int) * 1099511627776 * (2377456128491 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P00LogDown - (1 : Rat)) / (q11EdgeS000G016082P00LogDown + (1 : Rat))) = N3.frac (178432872939) (2377456128491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P00LogDown = ((q11EdgeS000G016082P00LogDown - (1 : Rat)) / (q11EdgeS000G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P00LogDown = N3.frac (178432872939) (2377456128491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt23 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178432872939 : Int) * 2377456128491 = (178432872939 : Int) * 2377456128491 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P00LogDown = q11EdgeS000G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P00LogH0 : Rat := ((2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172 : Rat) / 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385)
def q11EdgeS000G016082P00LogH1 : Rat := ((394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841 : Rat) / 1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755)
def q11EdgeS000G016082P00LogH2 : Rat := ((13961024941829442032605432572830981270890787820893131595490487900130666806112 : Rat) / 69524167793969477253322556011525716696942507292087510975613669344799998439785)
def q11EdgeS000G016082P00LogH3 : Rat := ((352979904254706461098547569969231691975900259464711 : Rat) / 2460032085582323162745374849836832744444303975643197)
def q11EdgeS000G016082P00LogH4 : Rat := ((62461818683200945187787380 : Rat) / 559577466647042015891771019)
def q11EdgeS000G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P00LogP1 : Rat := ((31838290145265318497721 : Rat) / 5652297642899414301937081)
def q11EdgeS000G016082P00LogP2 : Rat := ((1013676719374098695647623832424322928282193841 : Rat) / 31948468643926274840849024023854970707068882800561)
def q11EdgeS000G016082P00LogP3 : Rat := ((32273733504933244254254183817870065302226651955642404238048238736361 : Rat) / 180582254010310330528110535094871991420629889070357171365230309986493502441)
def q11EdgeS000G016082P00LogP4 : Rat := ((1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281 : Rat) / 1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721)
def q11EdgeS000G016082P00LogP5 : Rat := ((32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601 : Rat) / 5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401)
def q11EdgeS000G016082P00LogP6 : Rat := ((1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321 : Rat) / 32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481)
theorem q11EdgeS000G016082P00LogH6_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 6 0 = q11EdgeS000G016082P00LogH6 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P00LogH5_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 5 1 = q11EdgeS000G016082P00LogH5 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5652297642899414301937081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH6)) = q11EdgeS000G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 5 0 q11EdgeS000G016082P00LogH6 q11EdgeS000G016082P00LogH5 q11EdgeS000G016082P00LogH6_exact hBridge32
theorem q11EdgeS000G016082P00LogH4_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 4 2 = q11EdgeS000G016082P00LogH4 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH4 = N3.frac (62461818683200945187787380) (559577466647042015891771019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62175274071893557321307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (1 : Int) * (62175274071893557321307891 : Int) = (31838290145265318497721 : Int) * 5652297642899414301937081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH5) = N3.frac (31838290145265318497721) (62175274071893557321307891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62175274071893557321307891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559577466647042015891771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62175274071893557321307891 + (31838290145265318497721 : Int) * 9) * (559577466647042015891771019 : Int) = (62461818683200945187787380 : Int) * 9 * 62175274071893557321307891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH5)) = N3.frac (62461818683200945187787380) (559577466647042015891771019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559577466647042015891771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559577466647042015891771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62461818683200945187787380 : Int) * 559577466647042015891771019 = (62461818683200945187787380 : Int) * 559577466647042015891771019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH5)) = q11EdgeS000G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 4 1 q11EdgeS000G016082P00LogH5 q11EdgeS000G016082P00LogH4 q11EdgeS000G016082P00LogH5_exact hBridge32
theorem q11EdgeS000G016082P00LogH3_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 3 3 = q11EdgeS000G016082P00LogH3 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH3 = N3.frac (352979904254706461098547569969231691975900259464711) (2460032085582323162745374849836832744444303975643197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH4 = N3.frac (62461818683200945187787380) (559577466647042015891771019) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559577466647042015891771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351433155083189023249339264262404677777757710806171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (62461818683200945187787380 : Int) * (351433155083189023249339264262404677777757710806171 : Int) = (220964167359633978458329386689573456877506951220 : Int) * 5652297642899414301937081 * 559577466647042015891771019 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH4) = N3.frac (220964167359633978458329386689573456877506951220) (351433155083189023249339264262404677777757710806171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351433155083189023249339264262404677777757710806171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2460032085582323162745374849836832744444303975643197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351433155083189023249339264262404677777757710806171 + (220964167359633978458329386689573456877506951220 : Int) * 7) * (2460032085582323162745374849836832744444303975643197 : Int) = (352979904254706461098547569969231691975900259464711 : Int) * 7 * 351433155083189023249339264262404677777757710806171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH4)) = N3.frac (352979904254706461098547569969231691975900259464711) (2460032085582323162745374849836832744444303975643197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2460032085582323162745374849836832744444303975643197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2460032085582323162745374849836832744444303975643197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352979904254706461098547569969231691975900259464711 : Int) * 2460032085582323162745374849836832744444303975643197 = (352979904254706461098547569969231691975900259464711 : Int) * 2460032085582323162745374849836832744444303975643197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH4)) = q11EdgeS000G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 3 2 q11EdgeS000G016082P00LogH4 q11EdgeS000G016082P00LogH3 q11EdgeS000G016082P00LogH4_exact hBridge32
theorem q11EdgeS000G016082P00LogH2_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 2 4 = q11EdgeS000G016082P00LogH2 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH2 = N3.frac (13961024941829442032605432572830981270890787820893131595490487900130666806112) (69524167793969477253322556011525716696942507292087510975613669344799998439785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH3 = N3.frac (352979904254706461098547569969231691975900259464711) (2460032085582323162745374849836832744444303975643197) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2460032085582323162745374849836832744444303975643197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13904833558793895450664511202305143339388501458417502195122733868959999687957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (352979904254706461098547569969231691975900259464711 : Int) * (13904833558793895450664511202305143339388501458417502195122733868959999687957 : Int) = (11238276607109316388184274105167586300457272495125880073550806234133423631 : Int) * 5652297642899414301937081 * 2460032085582323162745374849836832744444303975643197 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH3) = N3.frac (11238276607109316388184274105167586300457272495125880073550806234133423631) (13904833558793895450664511202305143339388501458417502195122733868959999687957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13904833558793895450664511202305143339388501458417502195122733868959999687957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69524167793969477253322556011525716696942507292087510975613669344799998439785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13904833558793895450664511202305143339388501458417502195122733868959999687957 + (11238276607109316388184274105167586300457272495125880073550806234133423631 : Int) * 5) * (69524167793969477253322556011525716696942507292087510975613669344799998439785 : Int) = (13961024941829442032605432572830981270890787820893131595490487900130666806112 : Int) * 5 * 13904833558793895450664511202305143339388501458417502195122733868959999687957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH3)) = N3.frac (13961024941829442032605432572830981270890787820893131595490487900130666806112) (69524167793969477253322556011525716696942507292087510975613669344799998439785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69524167793969477253322556011525716696942507292087510975613669344799998439785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69524167793969477253322556011525716696942507292087510975613669344799998439785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13961024941829442032605432572830981270890787820893131595490487900130666806112 : Int) * 69524167793969477253322556011525716696942507292087510975613669344799998439785 = (13961024941829442032605432572830981270890787820893131595490487900130666806112 : Int) * 69524167793969477253322556011525716696942507292087510975613669344799998439785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH3)) = q11EdgeS000G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 2 3 q11EdgeS000G016082P00LogH3 q11EdgeS000G016082P00LogH2 q11EdgeS000G016082P00LogH3_exact hBridge32
theorem q11EdgeS000G016082P00LogH1_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 1 5 = q11EdgeS000G016082P00LogH1 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH1 = N3.frac (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841) (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH2 = N3.frac (13961024941829442032605432572830981270890787820893131595490487900130666806112) (69524167793969477253322556011525716696942507292087510975613669344799998439785) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69524167793969477253322556011525716696942507292087510975613669344799998439785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (13961024941829442032605432572830981270890787820893131595490487900130666806112 : Int) * (392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585 : Int) = (444495162823251640701761911530525151817448621120066847946990456243374649293122311762839637020870752 : Int) * 5652297642899414301937081 * 69524167793969477253322556011525716696942507292087510975613669344799998439785 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH2) = N3.frac (444495162823251640701761911530525151817448621120066847946990456243374649293122311762839637020870752) (392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585 + (444495162823251640701761911530525151817448621120066847946990456243374649293122311762839637020870752 : Int) * 3) * (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 : Int) = (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841 : Int) * 3 * 392971289746397048943097266089032951665148667112975147706498135931318769475137885951784843703237167585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH2)) = N3.frac (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841) (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841 : Int) * 1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 = (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841 : Int) * 1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH2)) = q11EdgeS000G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 1 4 q11EdgeS000G016082P00LogH2 q11EdgeS000G016082P00LogH1 q11EdgeS000G016082P00LogH2_exact hBridge32
theorem q11EdgeS000G016082P00LogH0_exact : hsum (q11EdgeS000G016082P00LogY ^ 2) 0 6 = q11EdgeS000G016082P00LogH0 := by
  have hBridge1 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt2 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge6 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge8 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P00LogH0 = N3.frac (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172) (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P00LogH1 = N3.frac (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841) (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755) := rfl
  have hInt19 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31838290145265318497721 : Int) * (394304775234866803865202551823624527120601012976335348250339107300048893423017252887073362614299779841 : Int) * (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) = (4184663279863772057499552579832001619080445388804760572989142238126977859755290238517441337904644923738840623228251720080787 : Int) * 5652297642899414301937081 * 1178913869239191146829291798267098854995446001338925443119494407793956308425413657855354531109711502755 := rfl
  have hBridge23 : ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH1) = N3.frac (4184663279863772057499552579832001619080445388804760572989142238126977859755290238517441337904644923738840623228251720080787) (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 + (4184663279863772057499552579832001619080445388804760572989142238126977859755290238517441337904644923738840623228251720080787 : Int) * 1) * (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) = (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172 : Int) * 1 * 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH1)) = N3.frac (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172) (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172 : Int) * 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 = (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172 : Int) * 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P00LogY ^ 2) * q11EdgeS000G016082P00LogH1)) = q11EdgeS000G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 0 5 q11EdgeS000G016082P00LogH1 q11EdgeS000G016082P00LogH0 q11EdgeS000G016082P00LogH1_exact hBridge32
theorem q11EdgeS000G016082P00LogP0_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P00LogP0 := by
  have hBridge1 : q11EdgeS000G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P00LogP1_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P00LogP1 := by
  have hBridge1 : q11EdgeS000G016082P00LogP1 = N3.frac (31838290145265318497721) (5652297642899414301937081) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31838290145265318497721 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 1 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP0 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31838290145265318497721 : Int) * 5652297642899414301937081 = (31838290145265318497721 : Int) * 5652297642899414301937081 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP0 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 0 q11EdgeS000G016082P00LogP0 q11EdgeS000G016082P00LogP1 q11EdgeS000G016082P00LogP0_exact hBridge19
theorem q11EdgeS000G016082P00LogP2_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P00LogP2 := by
  have hBridge1 : q11EdgeS000G016082P00LogP2 = N3.frac (1013676719374098695647623832424322928282193841) (31948468643926274840849024023854970707068882800561) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP1 = N3.frac (31838290145265318497721) (5652297642899414301937081) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31948468643926274840849024023854970707068882800561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31838290145265318497721 : Int) * (31838290145265318497721 : Int) * (31948468643926274840849024023854970707068882800561 : Int) = (1013676719374098695647623832424322928282193841 : Int) * 5652297642899414301937081 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP1 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (1013676719374098695647623832424322928282193841) (31948468643926274840849024023854970707068882800561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31948468643926274840849024023854970707068882800561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31948468643926274840849024023854970707068882800561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013676719374098695647623832424322928282193841 : Int) * 31948468643926274840849024023854970707068882800561 = (1013676719374098695647623832424322928282193841 : Int) * 31948468643926274840849024023854970707068882800561 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP1 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 1 q11EdgeS000G016082P00LogP1 q11EdgeS000G016082P00LogP2 q11EdgeS000G016082P00LogP1_exact hBridge19
theorem q11EdgeS000G016082P00LogP3_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P00LogP3 := by
  have hBridge1 : q11EdgeS000G016082P00LogP3 = N3.frac (32273733504933244254254183817870065302226651955642404238048238736361) (180582254010310330528110535094871991420629889070357171365230309986493502441) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP2 = N3.frac (1013676719374098695647623832424322928282193841) (31948468643926274840849024023854970707068882800561) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (31948468643926274840849024023854970707068882800561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180582254010310330528110535094871991420629889070357171365230309986493502441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1013676719374098695647623832424322928282193841 : Int) * (31838290145265318497721 : Int) * (180582254010310330528110535094871991420629889070357171365230309986493502441 : Int) = (32273733504933244254254183817870065302226651955642404238048238736361 : Int) * 31948468643926274840849024023854970707068882800561 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP2 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (32273733504933244254254183817870065302226651955642404238048238736361) (180582254010310330528110535094871991420629889070357171365230309986493502441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180582254010310330528110535094871991420629889070357171365230309986493502441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180582254010310330528110535094871991420629889070357171365230309986493502441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32273733504933244254254183817870065302226651955642404238048238736361 : Int) * 180582254010310330528110535094871991420629889070357171365230309986493502441 = (32273733504933244254254183817870065302226651955642404238048238736361 : Int) * 180582254010310330528110535094871991420629889070357171365230309986493502441 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP2 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 2 q11EdgeS000G016082P00LogP2 q11EdgeS000G016082P00LogP3 q11EdgeS000G016082P00LogP2_exact hBridge19
theorem q11EdgeS000G016082P00LogP4_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P00LogP4 := by
  have hBridge1 : q11EdgeS000G016082P00LogP4 = N3.frac (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281) (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP3 = N3.frac (32273733504933244254254183817870065302226651955642404238048238736361) (180582254010310330528110535094871991420629889070357171365230309986493502441) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (180582254010310330528110535094871991420629889070357171365230309986493502441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32273733504933244254254183817870065302226651955642404238048238736361 : Int) * (31838290145265318497721 : Int) * (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 : Int) = (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281 : Int) * 180582254010310330528110535094871991420629889070357171365230309986493502441 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP3 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281) (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281 : Int) * 1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 = (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281 : Int) * 1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP3 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 3 q11EdgeS000G016082P00LogP3 q11EdgeS000G016082P00LogP4 q11EdgeS000G016082P00LogP3_exact hBridge19
theorem q11EdgeS000G016082P00LogP5_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P00LogP5 := by
  have hBridge1 : q11EdgeS000G016082P00LogP5 = N3.frac (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601) (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP4 = N3.frac (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281) (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027540491401035237912475647281440450016225533515637479129476042816413241833006259898333281 : Int) * (31838290145265318497721 : Int) * (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 : Int) = (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601 : Int) * 1020704648691940386865187704127358316013373161332402981055839314107321479156202301173467126501914721 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP4 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601) (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601 : Int) * 5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 = (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601 : Int) * 5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP4 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 4 q11EdgeS000G016082P00LogP4 q11EdgeS000G016082P00LogP5 q11EdgeS000G016082P00LogP4_exact hBridge19
theorem q11EdgeS000G016082P00LogP6_exact : (q11EdgeS000G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P00LogP6 := by
  have hBridge1 : q11EdgeS000G016082P00LogP6 = N3.frac (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321) (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481) := rfl
  have hBridge2 : q11EdgeS000G016082P00LogP5 = N3.frac (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601) (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401) := rfl
  have hBridge3 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hInt4 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge8 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge10 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge9.trans hBridge8
  have hInt11 : (5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32715132301234662957552524561260303383976667351711515103787730944639683836229215575369077895617230417306696952601 : Int) * (31838290145265318497721 : Int) * (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 : Int) = (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321 : Int) * 5769326479897929392169863292213375647096999714010301134695762416710894008127497364058326753624986909908519834319365769669401 * 5652297642899414301937081 := rfl
  have hBridge15 : (q11EdgeS000G016082P00LogP5 * (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321) (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321 : Int) * 32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 = (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321 : Int) * 32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 := rfl
  have hBridge19 : (q11EdgeS000G016082P00LogP5 * (q11EdgeS000G016082P00LogY ^ 2)) = q11EdgeS000G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00LogY ^ 2) 5 q11EdgeS000G016082P00LogP5 q11EdgeS000G016082P00LogP6 q11EdgeS000G016082P00LogP5_exact hBridge19
def q11EdgeS000G016082P00LogPositive : QI := ⟨((422399707221 : Rat) / 274877906944), ((844799414443 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082P00LogPositive_exact : logPos q11EdgeS000G016082P00LogArgument q11EdgeS000G016082P00LogK = q11EdgeS000G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P00LogArgument q11EdgeS000G016082P00LogK q11EdgeS000G016082P00LogDown q11EdgeS000G016082P00LogUp q11EdgeS000G016082P00LogY q11EdgeS000G016082P00LogH0 q11EdgeS000G016082P00LogP6 q11EdgeS000G016082P00LogPositive
    q11EdgeS000G016082P00LogDown_exact q11EdgeS000G016082P00LogUp_exact q11EdgeS000G016082P00LogY_exact q11EdgeS000G016082P00LogH0_exact q11EdgeS000G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00LogDown = N3.frac (1277944500715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P00LogUp = N3.frac (319486125179) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G016082P00LogY = N3.frac (178432872939) (2377456128491) := rfl
  have hBridge7 : q11EdgeS000G016082P00LogH0 = N3.frac (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172) (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385) := rfl
  have hBridge8 : q11EdgeS000G016082P00LogP6 = N3.frac (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321) (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277944500715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277944500714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377456128491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377456128490 rfl
  have hInt15 : (0 : Int) * 2377456128491 ≤ (178432872939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178432872939 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178432872939 : Int) * (2225375358040566588042896920081981625751425335282770697430857672671821170988841775400973241483524605238518976836184073042800172 : Int) * (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) = (397080118502834050011826982822462664891036727248656097490552640845644319648782197496897034174568709748404790382351116922861458199243345508 : Int) * 2377456128491 * 2221190694760702815985397367502149624132344889893965936857868530433694193129086485162455800145619960314780136212955821322719385 := rfl
  have hBridge21 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0) = N3.frac (397080118502834050011826982822462664891036727248656097490552640845644319648782197496897034174568709748404790382351116922861458199243345508) (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (397080118502834050011826982822462664891036727248656097490552640845644319648782197496897034174568709748404790382351116922861458199243345508 : Int) * (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) = (794160237005668100023653965644925329782073454497312194981105281691288639297564394993794068349137419496809580764702233845722916398486691016 : Int) * 1 * 5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) = N3.frac (794160237005668100023653965644925329782073454497312194981105281691288639297564394993794068349137419496809580764702233845722916398486691016) (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77528726579103437505367356184795102639757445440840755669767820132733141650656555799657205883331818740426092663436465404125948911369218673731410748710178044182171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178432872939 : Int) * (1041593874347450670728748438468033968617319017382209362216615813032146948630035573347422559171634584284912238652860469171521706063522321 : Int) * (77528726579103437505367356184795102639757445440840755669767820132733141650656555799657205883331818740426092663436465404125948911369218673731410748710178044182171 : Int) = (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 2377456128491 * 32609950463444241452608724492755064169922175292989872409081860786233590597140921380847038488584014300907150805556759514090844241206798896311272958481 := rfl
  have hBridge31 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) = N3.frac (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419) (77528726579103437505367356184795102639757445440840755669767820132733141650656555799657205883331818740426092663436465404125948911369218673731410748710178044182171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377456128491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178432872939 : Int) * (178432872939 : Int) * (5652297642899414301937081 : Int) = (31838290145265318497721 : Int) * 2377456128491 * 2377456128491 := rfl
  have hBridge36 : (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) = N3.frac (31838290145265318497721) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082P00LogY ^ 2) = (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogY) := pow_two q11EdgeS000G016082P00LogY
  have hBridge38 : (q11EdgeS000G016082P00LogY ^ 2) = N3.frac (31838290145265318497721) (5652297642899414301937081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5652297642899414301937081 - (31838290145265318497721 : Int) * 1) * (5652297642899414301937081 : Int) = (5620459352754148983439360 : Int) * 1 * 5652297642899414301937081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2)) = N3.frac (5620459352754148983439360) (5652297642899414301937081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77528726579103437505367356184795102639757445440840755669767820132733141650656555799657205883331818740426092663436465404125948911369218673731410748710178044182171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5652297642899414301937081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77092022384213896629358162579474515136219502937035019457940452005277453772214708703568071945941132446585650779640012068255688999115425754101976750929328482549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5620459352754148983439360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 5652297642899414301937081 * (77092022384213896629358162579474515136219502937035019457940452005277453772214708703568071945941132446585650779640012068255688999115425754101976750929328482549760 : Int) = (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 77528726579103437505367356184795102639757445440840755669767820132733141650656555799657205883331818740426092663436465404125948911369218673731410748710178044182171 * (5620459352754148983439360 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))) = N3.frac (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419) (77092022384213896629358162579474515136219502937035019457940452005277453772214708703568071945941132446585650779640012068255688999115425754101976750929328482549760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77092022384213896629358162579474515136219502937035019457940452005277453772214708703568071945941132446585650779640012068255688999115425754101976750929328482549760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * (38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 : Int) = (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 1 * 77092022384213896629358162579474515136219502937035019457940452005277453772214708703568071945941132446585650779640012068255688999115425754101976750929328482549760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2)))) = N3.frac (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419) (38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G016082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G016082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G016082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319486125179 : Int) * 1099511627776 - (1277944500715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277944500715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277944500715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277944500715 : Int) = (1 : Int) * 1099511627776 * (1277944500715 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) / q11EdgeS000G016082P00LogDown) = N3.frac (1) (1277944500715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((794160237005668100023653965644925329782073454497312194981105281691288639297564394993794068349137419496809580764702233845722916398486691016 : Int) * 38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 - (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035) * (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) = (446354533166381577717947783788435562259234399294120920428043479599127877796135654420694684747125941507380744093099991659158527986954744582701617195178309609679713 : Int) * 5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 * 38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) = N3.frac (446354533166381577717947783788435562259234399294120920428043479599127877796135654420694684747125941507380744093099991659158527986954744582701617195178309609679713) (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((446354533166381577717947783788435562259234399294120920428043479599127877796135654420694684747125941507380744093099991659158527986954744582701617195178309609679713 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) * (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Int) = (434964715579137786414721116664868424968327566707322170261701121376239197958521623457007710056059446877879130391522915026412144339249422816984654373597195838158595090068630840209 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogK : Rat) * L2.lo)) = N3.frac (434964715579137786414721116664868424968327566707322170261701121376239197958521623457007710056059446877879130391522915026412144339249422816984654373597195838158595090068630840209) (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((794160237005668100023653965644925329782073454497312194981105281691288639297564394993794068349137419496809580764702233845722916398486691016 : Int) * 38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 + (185854587435479397068713096655661364935429997743388095527493636761343256807279697578150664403814482870647831654311896624578059175312984165783371419 : Int) * 5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035) * (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) = (446354533166410199324412847615584144076119371144320976647695961365839111816196901282243005820552976709698931523462071425233292019034929603814615394739840248878239 : Int) * 5280783429806015034578844412531883784509895506936875927743937877695154205575706008017843081800113264880990244326723577277533575762096498035 * 38546011192106948314679081289737257568109751468517509728970226002638726886107354351784035972970566223292825389820006034127844499557712877050988375464664241274880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) = N3.frac (446354533166410199324412847615584144076119371144320976647695961365839111816196901282243005820552976709698931523462071425233292019034929603814615394739840248878239) (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277944500715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((446354533166410199324412847615584144076119371144320976647695961365839111816196901282243005820552976709698931523462071425233292019034929603814615394739840248878239 : Int) * 1277944500715 + (1 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) * (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) = (446354533168732712438348263546218429734773760741683430416980694626236666734285230003714956479783425331347964665914258400616672734886617071174886010850581063046303 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 * 1277944500715 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) / q11EdgeS000G016082P00LogDown)) = N3.frac (446354533168732712438348263546218429734773760741683430416980694626236666734285230003714956479783425331347964665914258400616672734886617071174886010850581063046303) (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((446354533168732712438348263546218429734773760741683430416980694626236666734285230003714956479783425331347964665914258400616672734886617071174886010850581063046303 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760) * (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Int) = (434964715579362008095012918640249068576039352974238640565658690188920442373462551953123073718122856339295562020003037968368210457295625802531620627698392054401618219514809113711 : Int) * 2968042861792235020230289259309768832744450863075848249130707402203181970230266285087370769918733599193547555016140464627844026465943891532926104910779146578165760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) / q11EdgeS000G016082P00LogDown)) + ((q11EdgeS000G016082P00LogK : Rat) * L2.hi)) = N3.frac (434964715579362008095012918640249068576039352974238640565658690188920442373462551953123073718122856339295562020003037968368210457295625802531620627698392054401618219514809113711) (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689598828884 : Int) * 283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 ≤ (434964715579137786414721116664868424968327566707322170261701121376239197958521623457007710056059446877879130391522915026412144339249422816984654373597195838158595090068630840209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210928060333265197269476518092341148867664341761357074884489312297848278865944285950857314183194708649683703456665794838247931356761716140727161685177013542641626673832142045184 rfl
  have hInt114 : (434964715579137786414721116664868424968327566707322170261701121376239197958521623457007710056059446877879130391522915026412144339249422816984654373597195838158595090068630840209 : Int) * 1099511627776 < ((1689598828884 : Int)+1) * 283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72126564395150770693769756789953394660363275032833164938919520462312355196848137782603185572543892957977310624921087240670909668203941239655958366281263833358373326167857954815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogK : Rat) * L2.lo))) = N3.frac (1689598828884) 1099511627776 := root129_rdn_cert (1689598828884 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689598828886 : Int)-1) * 283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 < (434964715579362008095012918640249068576039352974238640565658690188920442373462551953123073718122856339295562020003037968368210457295625802531620627698392054401618219514809113711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174407780285158277925253973527761910337567405095918815127767157234696710451779054974936530277836313465613146145795135689791103746651926505691529183857188427226657554301490036735 rfl
  have hInt118 : (434964715579362008095012918640249068576039352974238640565658690188920442373462551953123073718122856339295562020003037968368210457295625802531620627698392054401618219514809113711 : Int) * 1099511627776 ≤ (1689598828886 : Int) * 283054624728415967963246274882294543528027616794190239823408832760160634062792423733460499755738601607661014081586882078918841024965657380383120051458277376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108646844443257690037992301354532633190460211698271424695641675525463923611013368758523969477902288142047867935791746389127737278313730874691590867601088948773342445698509963264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) / q11EdgeS000G016082P00LogDown)) + ((q11EdgeS000G016082P00LogK : Rat) * L2.hi))) = N3.frac (1689598828886) 1099511627776 := root129_rup_cert (1689598828886 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082P00LogPositive.lo = N3.frac (422399707221) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G016082P00LogPositive.hi = N3.frac (844799414443) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689598828884 : Int) * 274877906944 = (422399707221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogK : Rat) * L2.lo))) = q11EdgeS000G016082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689598828886 : Int) * 549755813888 = (844799414443 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P00LogY * q11EdgeS000G016082P00LogP6) / ((1 : Rat) - (q11EdgeS000G016082P00LogY ^ 2))))) + ((q11EdgeS000G016082P00LogUp - q11EdgeS000G016082P00LogDown) / q11EdgeS000G016082P00LogDown)) + ((q11EdgeS000G016082P00LogK : Rat) * L2.hi))) = q11EdgeS000G016082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082P00LogValue : QI := ⟨((422399707221 : Rat) / 274877906944), ((844799414443 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082P00LogValue_exact : logI q11EdgeS000G016082P00LogArgument = q11EdgeS000G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P00LogArgument q11EdgeS000G016082P00LogK q11EdgeS000G016082P00LogPositive q11EdgeS000G016082P00LogValue q11EdgeS000G016082P00LogK_exact q11EdgeS000G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00LogArgument = N3.frac (116265611943696048608475178354295376605879521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (116265611943696048608475178354295376605879521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116265611943696048608475178354295376605879520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P00LogPositive.lo = N3.frac (422399707221) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G016082P00LogPositive.hi = N3.frac (844799414443) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G016082P00LogValue.lo = N3.frac (422399707221) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G016082P00LogValue.hi = N3.frac (844799414443) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422399707221 : Int) * 274877906944 = (422399707221 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G016082P00LogPositive.lo = q11EdgeS000G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844799414443 : Int) * 549755813888 = (844799414443 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G016082P00LogPositive.hi = q11EdgeS000G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P00AtanMagnitude : Rat := ((47081569826605349859 : Rat) / 632800850000000000)
def q11EdgeS000G016082P00AtanReduced : Rat := ((632800850000000000 : Rat) / 47081569826605349859)
def q11EdgeS000G016082P00AtanRatio : Rat := ((632800850000000000 : Rat) / 47081569826605349859)
def q11EdgeS000G016082P00AtanDown : Rat := ((14778009637 : Rat) / 1099511627776)
def q11EdgeS000G016082P00AtanUp : Rat := ((7389004819 : Rat) / 549755813888)
def q11EdgeS000G016082P00AtanIndex : Nat := 0
theorem q11EdgeS000G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P00AtanArgument = q11EdgeS000G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P00AtanArgument = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (632800850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632800849999999999 rfl
  have hInt5 : (0 : Int) * 632800850000000000 ≤ (47081569826605349859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47081569826605349859 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P00AtanMagnitude = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hInt8 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47081569826605349859 : Int) * 632800850000000000 = (47081569826605349859 : Int) * 632800850000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P00AtanArgument = q11EdgeS000G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P00AtanMagnitude = q11EdgeS000G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P00AtanMagnitude = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (632800850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632800849999999999 rfl
  have hInt5 : (1 : Int) * 632800850000000000 < (47081569826605349859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46448768976605349858 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (632800850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 632800850000000000 * (47081569826605349859 : Int) = (632800850000000000 : Int) * 1 * (47081569826605349859 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P00AtanMagnitude) = N3.frac (632800850000000000) (47081569826605349859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P00AtanReduced = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hInt14 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (632800850000000000 : Int) * 47081569826605349859 = (632800850000000000 : Int) * 47081569826605349859 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P00AtanMagnitude) = q11EdgeS000G016082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P00AtanIndex_exact : atIdx q11EdgeS000G016082P00AtanReduced = q11EdgeS000G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P00AtanReduced = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (47081569826605349859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47081569826605349858 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (632800850000000000 : Int) * 8 < (1 : Int) * 47081569826605349859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42019163026605349858 rfl
  have hBridge13 : q11EdgeS000G016082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P00AtanIndex]
theorem q11EdgeS000G016082P00AtanRatio_exact : (q11EdgeS000G016082P00AtanReduced - (q11EdgeS000G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P00AtanReduced * ((q11EdgeS000G016082P00AtanIndex : Rat) / 4)) = q11EdgeS000G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P00AtanReduced = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((632800850000000000 : Int) * 1 - (0 : Int) * 47081569826605349859) * (47081569826605349859 : Int) = (632800850000000000 : Int) * 47081569826605349859 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P00AtanReduced - ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (632800850000000000) (47081569826605349859) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (632800850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 47081569826605349859 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P00AtanReduced * ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P00AtanReduced * ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (632800850000000000 : Int) * 1 * (47081569826605349859 : Int) = (632800850000000000 : Int) * 47081569826605349859 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P00AtanReduced - ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P00AtanReduced * ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (632800850000000000) (47081569826605349859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P00AtanRatio = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hInt35 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47081569826605349859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (632800850000000000 : Int) * 47081569826605349859 = (632800850000000000 : Int) * 47081569826605349859 := rfl
  have hBridge38 : ((q11EdgeS000G016082P00AtanReduced - ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P00AtanReduced * ((q11EdgeS000G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P00AtanDown_exact : rdn q11EdgeS000G016082P00AtanRatio = q11EdgeS000G016082P00AtanDown := by
  have hBridge1 : q11EdgeS000G016082P00AtanRatio = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hInt2 : 0 < (47081569826605349859 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14778009637 : Int) * 47081569826605349859 ≤ (632800850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18874130387941408817 rfl
  have hInt4 : (632800850000000000 : Int) * 1099511627776 < ((14778009637 : Int)+1) * 47081569826605349859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28207439438663941041 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P00AtanRatio) = N3.frac (14778009637) 1099511627776 := root129_rdn_cert (14778009637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14778009637 : Int) * 1099511627776 = (14778009637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P00AtanRatio) = q11EdgeS000G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P00AtanUp_exact : rup q11EdgeS000G016082P00AtanRatio = q11EdgeS000G016082P00AtanUp := by
  have hBridge1 : q11EdgeS000G016082P00AtanRatio = N3.frac (632800850000000000) (47081569826605349859) := rfl
  have hInt2 : 0 < (47081569826605349859 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14778009638 : Int)-1) * 47081569826605349859 < (632800850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18874130387941408816 rfl
  have hInt4 : (632800850000000000 : Int) * 1099511627776 ≤ (14778009638 : Int) * 47081569826605349859 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28207439438663941042 rfl
  have hBridge5 : (rup q11EdgeS000G016082P00AtanRatio) = N3.frac (14778009638) 1099511627776 := root129_rup_cert (14778009638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P00AtanUp = N3.frac (7389004819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14778009638 : Int) * 549755813888 = (7389004819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P00AtanRatio) = q11EdgeS000G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P00AtanH0 : Rat := ((8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082P00AtanH1 : Rat := ((2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082P00AtanH2 : Rat := ((1224267045614017365451796778084850244071775575883268492068979214161170340013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082P00AtanH3 : Rat := ((144668335807767540761834696210903627133055442092879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082P00AtanH4 : Rat := ((13296218509641439537922015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P00AtanP1 : Rat := ((218389568831264871769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P00AtanP2 : Rat := ((47694003774305777169415898621132013189361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P00AtanP3 : Rat := ((10415872920107358107531494787931210787320057843522988380049609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P00AtanP4 : Rat := ((2274717996023493718020343312101079265578297094096514444845853531024527263243588321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P00AtanP5 : Rat := ((496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P00AtanP6 : Rat := ((108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P00AtanH6_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 6 0 = q11EdgeS000G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P00AtanH5_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 5 1 = q11EdgeS000G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-218389568831264871769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH6)) = q11EdgeS000G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 5 0 q11EdgeS000G016082P00AtanH6 q11EdgeS000G016082P00AtanH5 q11EdgeS000G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cae0123054538e38 : q11EdgeS000G016082P00AtanH4 = N3.frac (13296218509641439537922015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanH4_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 4 2 = q11EdgeS000G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH4 = N3.frac (13296218509641439537922015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae0123054538e38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-218389568831264871769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-218389568831264871769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH5) = N3.frac (-218389568831264871769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-218389568831264871769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296218509641439537922015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH5)) = N3.frac (13296218509641439537922015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296218509641439537922015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296218509641439537922015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH5)) = q11EdgeS000G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 4 1 q11EdgeS000G016082P00AtanH5 q11EdgeS000G016082P00AtanH4 q11EdgeS000G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a15252d14bfbaae0 : q11EdgeS000G016082P00AtanH3 = N3.frac (144668335807767540761834696210903627133055442092879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanH3_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 3 3 = q11EdgeS000G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH3 = N3.frac (144668335807767540761834696210903627133055442092879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15252d14bfbaae0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH4 = N3.frac (13296218509641439537922015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae0123054538e38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-218389568831264871769 : Int) * (13296218509641439537922015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2903755427406877190014604001198830411697094535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH4) = N3.frac (-2903755427406877190014604001198830411697094535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2903755427406877190014604001198830411697094535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668335807767540761834696210903627133055442092879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH4)) = N3.frac (144668335807767540761834696210903627133055442092879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668335807767540761834696210903627133055442092879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668335807767540761834696210903627133055442092879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH4)) = q11EdgeS000G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 3 2 q11EdgeS000G016082P00AtanH4 q11EdgeS000G016082P00AtanH3 q11EdgeS000G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_654deb98afa0cbcb : q11EdgeS000G016082P00AtanH2 = N3.frac (1224267045614017365451796778084850244071775575883268492068979214161170340013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanH2_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 2 4 = q11EdgeS000G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH2 = N3.frac (1224267045614017365451796778084850244071775575883268492068979214161170340013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654deb98afa0cbcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH3 = N3.frac (144668335807767540761834696210903627133055442092879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15252d14bfbaae0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-218389568831264871769 : Int) * (144668335807767540761834696210903627133055442092879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31594055480594989885677985998457479334152930307089181858776666923032951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH3) = N3.frac (-31594055480594989885677985998457479334152930307089181858776666923032951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31594055480594989885677985998457479334152930307089181858776666923032951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224267045614017365451796778084850244071775575883268492068979214161170340013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH3)) = N3.frac (1224267045614017365451796778084850244071775575883268492068979214161170340013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224267045614017365451796778084850244071775575883268492068979214161170340013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224267045614017365451796778084850244071775575883268492068979214161170340013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH3)) = q11EdgeS000G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 2 3 q11EdgeS000G016082P00AtanH3 q11EdgeS000G016082P00AtanH2 q11EdgeS000G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e29106b30e72119f : q11EdgeS000G016082P00AtanH1 = N3.frac (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanH1_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 1 5 = q11EdgeS000G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH1 = N3.frac (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29106b30e72119f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH2 = N3.frac (1224267045614017365451796778084850244071775575883268492068979214161170340013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654deb98afa0cbcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-218389568831264871769 : Int) * (1224267045614017365451796778084850244071775575883268492068979214161170340013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-267367152225971735868864642350969371632880016549991100929707108753955472892263835973872574792997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH2) = N3.frac (-267367152225971735868864642350969371632880016549991100929707108753955472892263835973872574792997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-267367152225971735868864642350969371632880016549991100929707108753955472892263835973872574792997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH2)) = N3.frac (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH2)) = q11EdgeS000G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 1 4 q11EdgeS000G016082P00AtanH2 q11EdgeS000G016082P00AtanH1 q11EdgeS000G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0fb77a4ffcf79ec : q11EdgeS000G016082P00AtanH0 = N3.frac (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanH0_exact : hsum (-q11EdgeS000G016082P00AtanDown ^ 2) 0 6 = q11EdgeS000G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge8 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (-218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P00AtanH0 = N3.frac (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0fb77a4ffcf79ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P00AtanH1 = N3.frac (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e29106b30e72119f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-218389568831264871769 : Int) * (2466797659336425173430381205983481722994490843305383958187903349925909827803747571440547337836952283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-538722877216455300258148847072521007661309031646589104256480943526449415084141789567889366664933812915192205357766798627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH1) = N3.frac (-538722877216455300258148847072521007661309031646589104256480943526449415084141789567889366664933812915192205357766798627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-538722877216455300258148847072521007661309031646589104256480943526449415084141789567889366664933812915192205357766798627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH1)) = N3.frac (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P00AtanDown ^ 2)) * q11EdgeS000G016082P00AtanH1)) = q11EdgeS000G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P00AtanDown ^ 2) 0 5 q11EdgeS000G016082P00AtanH1 q11EdgeS000G016082P00AtanH0 q11EdgeS000G016082P00AtanH1_exact hBridge33
theorem q11EdgeS000G016082P00AtanP0_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af4ac6b05691dda0 : q11EdgeS000G016082P00AtanP1 = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP1_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP1 = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af4ac6b05691dda0
  have hBridge2 : q11EdgeS000G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP0 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218389568831264871769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (218389568831264871769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP0 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 0 q11EdgeS000G016082P00AtanP0 q11EdgeS000G016082P00AtanP1 q11EdgeS000G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd83340dc8f9b577 : q11EdgeS000G016082P00AtanP2 = N3.frac (47694003774305777169415898621132013189361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP2_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP2 = N3.frac (47694003774305777169415898621132013189361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd83340dc8f9b577
  have hBridge2 : q11EdgeS000G016082P00AtanP1 = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af4ac6b05691dda0
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218389568831264871769 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47694003774305777169415898621132013189361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP1 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (47694003774305777169415898621132013189361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47694003774305777169415898621132013189361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47694003774305777169415898621132013189361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP1 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 1 q11EdgeS000G016082P00AtanP1 q11EdgeS000G016082P00AtanP2 q11EdgeS000G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_710b4c671a9fbf65 : q11EdgeS000G016082P00AtanP3 = N3.frac (10415872920107358107531494787931210787320057843522988380049609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP3_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP3 = N3.frac (10415872920107358107531494787931210787320057843522988380049609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_710b4c671a9fbf65
  have hBridge2 : q11EdgeS000G016082P00AtanP2 = N3.frac (47694003774305777169415898621132013189361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd83340dc8f9b577
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47694003774305777169415898621132013189361 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10415872920107358107531494787931210787320057843522988380049609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP2 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (10415872920107358107531494787931210787320057843522988380049609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10415872920107358107531494787931210787320057843522988380049609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10415872920107358107531494787931210787320057843522988380049609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP2 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 2 q11EdgeS000G016082P00AtanP2 q11EdgeS000G016082P00AtanP3 q11EdgeS000G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0717ad651b87b9d3 : q11EdgeS000G016082P00AtanP4 = N3.frac (2274717996023493718020343312101079265578297094096514444845853531024527263243588321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP4_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP4 = N3.frac (2274717996023493718020343312101079265578297094096514444845853531024527263243588321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0717ad651b87b9d3
  have hBridge2 : q11EdgeS000G016082P00AtanP3 = N3.frac (10415872920107358107531494787931210787320057843522988380049609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_710b4c671a9fbf65
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10415872920107358107531494787931210787320057843522988380049609 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2274717996023493718020343312101079265578297094096514444845853531024527263243588321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP3 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (2274717996023493718020343312101079265578297094096514444845853531024527263243588321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2274717996023493718020343312101079265578297094096514444845853531024527263243588321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2274717996023493718020343312101079265578297094096514444845853531024527263243588321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP3 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 3 q11EdgeS000G016082P00AtanP3 q11EdgeS000G016082P00AtanP4 q11EdgeS000G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c43c16473f2ec42a : q11EdgeS000G016082P00AtanP5 = N3.frac (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP5_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP5 = N3.frac (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c43c16473f2ec42a
  have hBridge2 : q11EdgeS000G016082P00AtanP4 = N3.frac (2274717996023493718020343312101079265578297094096514444845853531024527263243588321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0717ad651b87b9d3
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2274717996023493718020343312101079265578297094096514444845853531024527263243588321 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP4 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP4 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 4 q11EdgeS000G016082P00AtanP4 q11EdgeS000G016082P00AtanP5 q11EdgeS000G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f645ddc8f2f7229d : q11EdgeS000G016082P00AtanP6 = N3.frac (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanP6_exact : (q11EdgeS000G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P00AtanP6 = N3.frac (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f645ddc8f2f7229d
  have hBridge2 : q11EdgeS000G016082P00AtanP5 = N3.frac (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c43c16473f2ec42a
  have hBridge3 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778009637 : Int) * (14778009637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (218389568831264871769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P00AtanDown ^ 2) = (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanDown) := pow_two q11EdgeS000G016082P00AtanDown
  have hBridge10 : (q11EdgeS000G016082P00AtanDown ^ 2) = N3.frac (218389568831264871769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (496774682364289674204282748563001601010461974222840969469170186136365764862449050867061280667491009849 : Int) * (218389568831264871769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P00AtanP5 * (q11EdgeS000G016082P00AtanDown ^ 2)) = N3.frac (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P00AtanP5 * (q11EdgeS000G016082P00AtanDown ^ 2)) = q11EdgeS000G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P00AtanDown ^ 2) 5 q11EdgeS000G016082P00AtanP5 q11EdgeS000G016082P00AtanP6 q11EdgeS000G016082P00AtanP5_exact hBridge19
def q11EdgeS000G016082P00AtanSeries : QI := ⟨((2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Rat) / (45045 * 2 ^ 520)), ((2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P00AtanShifted : QI := ⟨((2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Rat) / (45045 * 2 ^ 520)), ((2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P00AtanPositive : QI := ⟨((4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082P00AtanValue : QI := ⟨((1712331706315 : Rat) / 1099511627776), ((1712331706317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f6da375c0848f83d : q11EdgeS000G016082P00AtanSeries.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ad421ec427e526d : q11EdgeS000G016082P00AtanSeries.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanSeries_exact : atser q11EdgeS000G016082P00AtanRatio = q11EdgeS000G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P00AtanRatio q11EdgeS000G016082P00AtanDown q11EdgeS000G016082P00AtanUp q11EdgeS000G016082P00AtanH0 q11EdgeS000G016082P00AtanP6 q11EdgeS000G016082P00AtanSeries
    q11EdgeS000G016082P00AtanDown_exact q11EdgeS000G016082P00AtanUp_exact q11EdgeS000G016082P00AtanH0_exact q11EdgeS000G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00AtanDown = N3.frac (14778009637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P00AtanUp = N3.frac (7389004819) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P00AtanH0 = N3.frac (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0fb77a4ffcf79ec
  have hBridge7 : q11EdgeS000G016082P00AtanP6 = N3.frac (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f645ddc8f2f7229d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14778009637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14778009637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14778009637 : Int) * (8946957104693921807857501782143363623544769263121612882853978189469817560873270597602153259749012652112489298680212297749213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (132218218314992394411842623659259302144339840271352583885799441747772775835217027027073369964521873174153295263955548717343783123165681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) = N3.frac (132218218314992394411842623659259302144339840271352583885799441747772775835217027027073369964521873174153295263955548717343783123165681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14778009637 : Int) * (108490408687825783209971014980720426522825548912656748884873748185469907255783776716932854706803567024733688261089301052881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) = N3.frac (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat)) = N3.frac (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((132218218314992394411842623659259302144339840271352583885799441747772775835217027027073369964521873174153295263955548717343783123165681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) - ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat))) = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((132218218314992394411842623659259302144339840271352583885799441747772775835217027027073369964521873174153295263955548717343783123165681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1603272305110757948854024453875757832357066362301056306293753254213185552799468876311089947939063922957489862480931463077069664614197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2077946233277696012363249964217196500173271374323506623536282092855087246402541356244376624482533338131156325523885638986934918543181282569140709242895733488733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) + ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat))) = N3.frac (2077946233277696012363249964217196500173271374323506623536282092855087246402541356244376624482533338131156325523885638986934918543181282569140709242895733488733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7389004819 : Int) * 1099511627776 - (14778009637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P00AtanUp - q11EdgeS000G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2077946233277696012363249964217196500173271374323506623536282092855087246402541356244376624482533338131156325523885638986934918543181282569140709242895733488733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) + ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P00AtanUp - q11EdgeS000G016082P00AtanDown)) = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P00AtanSeries.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6da375c0848f83d
  have hBridge52 : q11EdgeS000G016082P00AtanSeries.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ad421ec427e526d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) - ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat))) = q11EdgeS000G016082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanH0) + ((q11EdgeS000G016082P00AtanDown * q11EdgeS000G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P00AtanUp - q11EdgeS000G016082P00AtanDown)) = q11EdgeS000G016082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fd72008a707a2473 : q11EdgeS000G016082P00AtanShifted.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42aa45597aa0998e : q11EdgeS000G016082P00AtanShifted.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanShifted_exact : atanS q11EdgeS000G016082P00AtanReduced = q11EdgeS000G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P00AtanReduced q11EdgeS000G016082P00AtanRatio q11EdgeS000G016082P00AtanIndex q11EdgeS000G016082P00AtanSeries q11EdgeS000G016082P00AtanShifted
    q11EdgeS000G016082P00AtanIndex_exact q11EdgeS000G016082P00AtanRatio_exact q11EdgeS000G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00AtanSeries.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6da375c0848f83d
  have hBridge5 : q11EdgeS000G016082P00AtanSeries.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ad421ec427e526d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P00AtanSeries.lo) = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P00AtanSeries.hi) = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P00AtanShifted.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd72008a707a2473
  have hBridge17 : q11EdgeS000G016082P00AtanShifted.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42aa45597aa0998e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P00AtanSeries.lo) = q11EdgeS000G016082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P00AtanSeries.hi) = q11EdgeS000G016082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fa979005f0519aec : q11EdgeS000G016082P00AtanPositive.lo = N3.frac (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f418079241955900 : q11EdgeS000G016082P00AtanPositive.hi = N3.frac (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P00AtanPositive_exact : atanP q11EdgeS000G016082P00AtanMagnitude = q11EdgeS000G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P00AtanMagnitude q11EdgeS000G016082P00AtanReduced q11EdgeS000G016082P00AtanShifted q11EdgeS000G016082P00AtanPositive
    q11EdgeS000G016082P00AtanReduced_exact q11EdgeS000G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00AtanMagnitude = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (632800850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632800849999999999 rfl
  have hInt7 : (1 : Int) * 632800850000000000 < (47081569826605349859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46448768976605349858 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P00AtanShifted.lo = N3.frac (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd72008a707a2473
  have hBridge24 : q11EdgeS000G016082P00AtanShifted.hi = N3.frac (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42aa45597aa0998e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2077946233418315175812233834279780547389304550565952226872625718345537971648866226219512966840852526543651321364780043099298679871506736633614250054517574466653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P00AtanShifted.hi) = N3.frac (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2077946233277696012363238853540122082620685815934041264534503858385196500082338740534324927106652437811843489670546421273948823138434289714101585150119957103523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P00AtanShifted.lo) = N3.frac (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P00AtanPositive.lo = N3.frac (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa979005f0519aec
  have hBridge46 : q11EdgeS000G016082P00AtanPositive.hi = N3.frac (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f418079241955900
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P00AtanShifted.hi) = q11EdgeS000G016082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P00AtanShifted.lo) = q11EdgeS000G016082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P00AtanValue_exact : atanI q11EdgeS000G016082P00AtanArgument = q11EdgeS000G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P00AtanArgument q11EdgeS000G016082P00AtanMagnitude q11EdgeS000G016082P00AtanPositive q11EdgeS000G016082P00AtanValue
    q11EdgeS000G016082P00AtanMagnitude_exact q11EdgeS000G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00AtanArgument = N3.frac (47081569826605349859) (632800850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (632800850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632800849999999999 rfl
  have hInt7 : (0 : Int) * 632800850000000000 ≤ (47081569826605349859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47081569826605349859 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P00AtanPositive.lo = N3.frac (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa979005f0519aec
  have hBridge10 : q11EdgeS000G016082P00AtanPositive.hi = N3.frac (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f418079241955900
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712331706315 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 360593446809565187643505387075058437098284673200503482826847245706172604329406612933149427892052540029153508658159939703873627082693096549846040875587221440112748749737951232 rfl
  have hInt13 : (4592640916618416311504766877842828750159131333779313774047179540469839555340097636692766245561842313159585668060502396014093521469641374208495677910002972836214741362200686807 : Int) * 1099511627776 < ((1712331706315 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2588404151844069023051377210796925639133688146079693586018649947811634332851564693561188598284354515148080305072358928268330199339495054051897629629681616959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P00AtanPositive.lo) = N3.frac (1712331706315) 1099511627776 := root129_rdn_cert (1712331706315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712331706317 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360593463022083945445847561363514092871329465436316298089637209017110945209087891193156936038223079828155072535857092765389180347996495801554349212857525945878453218101428223 rfl
  have hInt17 : (4592640916621098409211028646322006544640351923195216185622837883645684309596955728084953745971437204343466656739019197331265202637237153342201161628455726054187944883184062249 : Int) * 1099511627776 ≤ (1712331706317 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2588404135631550265249035036508469983360643353843880770755859984500695991971883415301181090138183975349078741194661775206814646074191654800189321292411312454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082P00AtanPositive.hi) = N3.frac (1712331706317) 1099511627776 := root129_rup_cert (1712331706317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P00AtanValue.lo = N3.frac (1712331706315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082P00AtanValue.hi = N3.frac (1712331706317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712331706315 : Int) * 1099511627776 = (1712331706315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P00AtanPositive.lo) = q11EdgeS000G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712331706317 : Int) * 1099511627776 = (1712331706317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P00AtanPositive.hi) = q11EdgeS000G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P00 : EV := ⟨⟨((-499537800803 : Rat) / 1099511627776), ((-15610556275 : Rat) / 34359738368)⟩, ⟨((422399707221 : Rat) / 549755813888), ((844799414443 : Rat) / 1099511627776)⟩, ⟨((1712331706315 : Rat) / 1099511627776), ((1712331706317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082P00AtU_exact : edge q11EdgeS000G016082P00U q11EdgeS000G016082Y = q11EdgeS000G016082P00 := by
  refine q11Edge082_exact q11EdgeS000G016082P00U q11EdgeS000G016082Y q11EdgeS000G016082P00LogArgument q11EdgeS000G016082P00AtanArgument q11EdgeS000G016082P00LogValue q11EdgeS000G016082P00AtanValue q11EdgeS000G016082P00
    q11EdgeS000G016082P00LogArgument_exact q11EdgeS000G016082P00AtanArgument_exact q11EdgeS000G016082P00LogValue_exact q11EdgeS000G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P00U = N3.frac (10781679490292625117711) (5000800873831521445000) := rfl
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
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (10781679490292625117711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781679490292625117711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P00LogValue.lo = N3.frac (422399707221) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G016082P00LogValue.hi = N3.frac (844799414443) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422399707221 : Int) * (549755813888 : Int) = (422399707221 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) = N3.frac (422399707221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844799414443 : Int) * (1099511627776 : Int) = (844799414443 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) = N3.frac (844799414443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P00AtanValue.lo = N3.frac (1712331706315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082P00AtanValue.hi = N3.frac (1712331706317) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422399707221 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127356106667 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127356106667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781679490292625117711 : Int) * (-127356106667 : Int) * (2749219354485069672985300828160000 : Int) = (-1373112723215113755534645546879237 : Int) * 5000800873831521445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1373112723215113755534645546879237) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1712331706315 : Int) * (8591310482765842728079065088 : Int) = (387713086977376347210546875 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.lo) = N3.frac (387713086977376347210546875) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1373112723215113755534645546879237 : Int) * 8591310482765842728079065088 + (387713086977376347210546875 : Int) * 2749219354485069672985300828160000) * (2749219354485069672985300828160000 : Int) = (-1249044535382353324427270546879237 : Int) * 2749219354485069672985300828160000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.lo)) = N3.frac (-1249044535382353324427270546879237) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844799414443 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254712213333 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254712213333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781679490292625117711 : Int) * (-254712213333 : Int) * (5498438708970139345970601656320000 : Int) = (-2746225446419445831578998468640763 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2746225446419445831578998468640763) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1712331706317 : Int) * (8591310482765842728079065088 : Int) = (387713086977829195318828125 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.hi) = N3.frac (387713086977829195318828125) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2746225446419445831578998468640763 : Int) * 8591310482765842728079065088 + (387713086977829195318828125 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (-2498089070753635146574948468640763 : Int) * 5498438708970139345970601656320000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.hi)) = N3.frac (-2498089070753635146574948468640763) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749219354485069672985300828160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-499537800803 : Int) * 2749219354485069672985300828160000 ≤ (-1249044535382353324427270546879237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1546048654714293520489422245593088 rfl
  have hInt80 : (-1249044535382353324427270546879237 : Int) * 1099511627776 < ((-499537800803 : Int)+1) * 2749219354485069672985300828160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203170699770776152495878582566911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.lo))) = N3.frac (-499537800803) 1099511627776 := root129_rdn_cert (-499537800803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-499537800800 : Int)-1) * 5498438708970139345970601656320000 < (-2498089070753635146574948468640763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4268465384848890258377006395686911 rfl
  have hInt84 : (-2498089070753635146574948468640763 : Int) * 1099511627776 ≤ (-499537800800 : Int) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1229973324121249087593595260633088 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.hi))) = N3.frac (-499537800800) 1099511627776 := root129_rup_cert (-499537800800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P00.g.lo = N3.frac (-499537800803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-499537800803 : Int) * 1099511627776 = (-499537800803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.lo))) = q11EdgeS000G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P00.g.hi = N3.frac (-15610556275) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-499537800800 : Int) * 34359738368 = (-15610556275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P00AtanValue.hi))) = q11EdgeS000G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P00.l.lo = N3.frac (422399707221) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422399707221 : Int) * 549755813888 = (422399707221 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.lo) = q11EdgeS000G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P00.l.hi = N3.frac (844799414443) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844799414443 : Int) * 1099511627776 = (844799414443 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P00LogValue.hi) = q11EdgeS000G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P00.a.lo = N3.frac (1712331706315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712331706315 : Int) * 1099511627776 = (1712331706315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082P00AtanValue.lo = q11EdgeS000G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P00.a.hi = N3.frac (1712331706317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712331706317 : Int) * 1099511627776 = (1712331706317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082P00AtanValue.hi = q11EdgeS000G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P00_exact : edge (q11EdgeS000G016082X - pinnedEdge 0) q11EdgeS000G016082Y = q11EdgeS000G016082P00 := by
  rw [q11EdgeS000G016082P00U_exact]
  exact q11EdgeS000G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
