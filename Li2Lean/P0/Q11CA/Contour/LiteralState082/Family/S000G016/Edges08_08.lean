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
def q11EdgeS000G016082P08U : Rat := ((5780878616461103672711 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082P08LogArgument : Rat := ((33439556890556652227503281892939573006089521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082P08AtanArgument : Rat := ((5780878616461103672711 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082P08U_exact : q11EdgeS000G016082X - pinnedEdge 8 = q11EdgeS000G016082P08U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (40 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (5780878616461103672711 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 8) = N3.frac (5780878616461103672711) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P08U = N3.frac (5780878616461103672711) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5780878616461103672711 : Int) * 5000800873831521445000 = (5780878616461103672711 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 8) = q11EdgeS000G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P08LogArgument_exact : q11EdgeS000G016082P08U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P08LogArgument := by
  have hBridge1 : q11EdgeS000G016082P08U = N3.frac (5780878616461103672711) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5780878616461103672711 : Int) * (5780878616461103672711 : Int) * (25008009379714108465839870883494888025000000 : Int) = (33418557578257244178880781892939573006089521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082P08U * q11EdgeS000G016082P08U) = N3.frac (33418557578257244178880781892939573006089521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08U ^ 2) = (q11EdgeS000G016082P08U * q11EdgeS000G016082P08U) := pow_two q11EdgeS000G016082P08U
  have hBridge8 : (q11EdgeS000G016082P08U ^ 2) = N3.frac (33418557578257244178880781892939573006089521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33418557578257244178880781892939573006089521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P08U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P08LogArgument = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 = (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P08U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P08AtanArgument_exact : q11EdgeS000G016082P08U / q11EdgeS000G016082Y = q11EdgeS000G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P08U = N3.frac (5780878616461103672711) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5780878616461103672711 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (5780878616461103672711 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P08U / q11EdgeS000G016082Y) = N3.frac (5780878616461103672711) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P08AtanArgument = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5780878616461103672711 : Int) * 144911394650000000000 = (5780878616461103672711 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P08U / q11EdgeS000G016082Y) = q11EdgeS000G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P08LogK : Int := 1
def q11EdgeS000G016082P08LogDown : Rat := ((735108122173 : Rat) / 1099511627776)
def q11EdgeS000G016082P08LogUp : Rat := ((367554061087 : Rat) / 549755813888)
def q11EdgeS000G016082P08LogY : Rat := ((-364403505603 : Rat) / 1834619749949)
theorem q11EdgeS000G016082P08LogK_exact : logRed q11EdgeS000G016082P08LogArgument = q11EdgeS000G016082P08LogK := by
  have hBridge1 : q11EdgeS000G016082P08LogArgument = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8306273002940310839286258415103143695292881 : Int) * 33439556890556652227503281892939573006089521 + (-11106765213213171671494928512499901371540984 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P08LogArgument.num = (33439556890556652227503281892939573006089521 : Int) ∧ q11EdgeS000G016082P08LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (8306273002940310839286258415103143695292881) (-11106765213213171671494928512499901371540984) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33439556890556652227503281892939573006089521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33439556890556652227503281892939573006089521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33439556890556652227503281892939573006089521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33439556890556652227503281892939573006089521 : Int) * 1 * (25008009379714108465839870883494888025000000 : Int) = (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt41 : (4 : Int) * 25008009379714108465839870883494888025000000 < (33439556890556652227503281892939573006089521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286633152813522819150362144839166918268562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33439556890556652227503281892939573006089521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G016082P08LogDown_exact : rdn (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK) = q11EdgeS000G016082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogArgument = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33439556890556652227503281892939573006089521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK) = N3.frac (33439556890556652227503281892939573006089521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50016018759428216931679741766989776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735108122173 : Int) * 50016018759428216931679741766989776050000000 ≤ (33439556890556652227503281892939573006089521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31284185570490945530765286526569438436135296 rfl
  have hInt18 : (33439556890556652227503281892939573006089521 : Int) * 1099511627776 < ((735108122173 : Int)+1) * 50016018759428216931679741766989776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18731833188937271400914455240420337613864703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK)) = N3.frac (735108122173) 1099511627776 := root129_rdn_cert (735108122173 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P08LogDown = N3.frac (735108122173) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735108122173 : Int) * 1099511627776 = (735108122173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK)) = q11EdgeS000G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P08LogUp_exact : rup (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK) = q11EdgeS000G016082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogArgument = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33439556890556652227503281892939573006089521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (33439556890556652227503281892939573006089521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK) = N3.frac (33439556890556652227503281892939573006089521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50016018759428216931679741766989776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735108122174 : Int)-1) * 50016018759428216931679741766989776050000000 < (33439556890556652227503281892939573006089521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31284185570490945530765286526569438436135295 rfl
  have hInt18 : (33439556890556652227503281892939573006089521 : Int) * 1099511627776 ≤ (735108122174 : Int) * 50016018759428216931679741766989776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18731833188937271400914455240420337613864704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK)) = N3.frac (735108122174) 1099511627776 := root129_rup_cert (735108122174 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P08LogUp = N3.frac (367554061087) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735108122174 : Int) * 549755813888 = (367554061087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P08LogArgument / pow2z q11EdgeS000G016082P08LogK)) = q11EdgeS000G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P08LogY_exact : logCoordinate q11EdgeS000G016082P08LogDown = q11EdgeS000G016082P08LogY := by
  have hBridge1 : q11EdgeS000G016082P08LogDown = N3.frac (735108122173) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735108122173 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364403505603 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P08LogDown - (1 : Rat)) = N3.frac (-364403505603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735108122173 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834619749949 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P08LogDown + (1 : Rat)) = N3.frac (1834619749949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364403505603 : Int) * 1099511627776 * (1834619749949 : Int) = (-364403505603 : Int) * 1099511627776 * (1834619749949 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P08LogDown - (1 : Rat)) / (q11EdgeS000G016082P08LogDown + (1 : Rat))) = N3.frac (-364403505603) (1834619749949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P08LogDown = ((q11EdgeS000G016082P08LogDown - (1 : Rat)) / (q11EdgeS000G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P08LogDown = N3.frac (-364403505603) (1834619749949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt23 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364403505603 : Int) * 1834619749949 = (-364403505603 : Int) * 1834619749949 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P08LogDown = q11EdgeS000G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P08LogH0 : Rat := ((24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636 : Rat) / 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055)
def q11EdgeS000G016082P08LogH1 : Rat := ((7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727 : Rat) / 21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165)
def q11EdgeS000G016082P08LogH2 : Rat := ((431633562208847407677738037966846202077200116136835817612834722404210808736 : Rat) / 2097196267651622778996757466387529313131164865023449711770846315538903329055)
def q11EdgeS000G016082P08LogH3 : Rat := ((18366317484420071808710259532549211824709500316065 : Rat) / 124616899850712781806680346378592147146768955417211)
def q11EdgeS000G016082P08LogH4 : Rat := ((38219235129994045012071092 : Rat) / 333217133063390197264757499)
def q11EdgeS000G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P08LogP1 : Rat := ((132789914895755652393609 : Rat) / 3365829626902931285502601)
def q11EdgeS000G016082P08LogP2 : Rat := ((17633161498022028895100655314352077011064044881 : Rat) / 11328809077337525618789122398053831558797177765201)
def q11EdgeS000G016082P08LogP3 : Rat := ((2341506014665460468508521307905135150126955106466821650385325053565529 : Rat) / 38130841230029505072668317570682351147839361182244540214015387555252787801)
def q11EdgeS000G016082P08LogP4 : Rat := ((310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161 : Rat) / 128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401)
def q11EdgeS000G016082P08LogP5 : Rat := ((41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049 : Rat) / 431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001)
def q11EdgeS000G016082P08LogP6 : Rat := ((5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841 : Rat) / 1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601)
theorem q11EdgeS000G016082P08LogH6_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 6 0 = q11EdgeS000G016082P08LogH6 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P08LogH5_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 5 1 = q11EdgeS000G016082P08LogH5 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365829626902931285502601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH6)) = q11EdgeS000G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 5 0 q11EdgeS000G016082P08LogH6 q11EdgeS000G016082P08LogH5 q11EdgeS000G016082P08LogH6_exact hBridge32
theorem q11EdgeS000G016082P08LogH4_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 4 2 = q11EdgeS000G016082P08LogH4 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH4 = N3.frac (38219235129994045012071092) (333217133063390197264757499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37024125895932244140528611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (1 : Int) * (37024125895932244140528611 : Int) = (132789914895755652393609 : Int) * 3365829626902931285502601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH5) = N3.frac (132789914895755652393609) (37024125895932244140528611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37024125895932244140528611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333217133063390197264757499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37024125895932244140528611 + (132789914895755652393609 : Int) * 9) * (333217133063390197264757499 : Int) = (38219235129994045012071092 : Int) * 9 * 37024125895932244140528611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH5)) = N3.frac (38219235129994045012071092) (333217133063390197264757499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333217133063390197264757499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333217133063390197264757499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38219235129994045012071092 : Int) * 333217133063390197264757499 = (38219235129994045012071092 : Int) * 333217133063390197264757499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH5)) = q11EdgeS000G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 4 1 q11EdgeS000G016082P08LogH5 q11EdgeS000G016082P08LogH4 q11EdgeS000G016082P08LogH5_exact hBridge32
theorem q11EdgeS000G016082P08LogH3_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 3 3 = q11EdgeS000G016082P08LogH3 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH3 = N3.frac (18366317484420071808710259532549211824709500316065) (124616899850712781806680346378592147146768955417211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH4 = N3.frac (38219235129994045012071092) (333217133063390197264757499) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333217133063390197264757499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (38219235129994045012071092 : Int) * (124616899850712781806680346378592147146768955417211 : Int) = (563903220032531550613067192750333660885363827892 : Int) * 3365829626902931285502601 * 333217133063390197264757499 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH4) = N3.frac (563903220032531550613067192750333660885363827892) (124616899850712781806680346378592147146768955417211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124616899850712781806680346378592147146768955417211 + (563903220032531550613067192750333660885363827892 : Int) * 7) * (124616899850712781806680346378592147146768955417211 : Int) = (18366317484420071808710259532549211824709500316065 : Int) * 7 * 124616899850712781806680346378592147146768955417211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH4)) = N3.frac (18366317484420071808710259532549211824709500316065) (124616899850712781806680346378592147146768955417211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18366317484420071808710259532549211824709500316065 : Int) * 124616899850712781806680346378592147146768955417211 = (18366317484420071808710259532549211824709500316065 : Int) * 124616899850712781806680346378592147146768955417211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH4)) = q11EdgeS000G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 3 2 q11EdgeS000G016082P08LogH4 q11EdgeS000G016082P08LogH3 q11EdgeS000G016082P08LogH4_exact hBridge32
theorem q11EdgeS000G016082P08LogH2_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 2 4 = q11EdgeS000G016082P08LogH2 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH2 = N3.frac (431633562208847407677738037966846202077200116136835817612834722404210808736) (2097196267651622778996757466387529313131164865023449711770846315538903329055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH3 = N3.frac (18366317484420071808710259532549211824709500316065) (124616899850712781806680346378592147146768955417211) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124616899850712781806680346378592147146768955417211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419439253530324555799351493277505862626232973004689942354169263107780665811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (18366317484420071808710259532549211824709500316065 : Int) * (419439253530324555799351493277505862626232973004689942354169263107780665811 : Int) = (2438861735704570375677308937868067890193428626429175051733091859286028585 : Int) * 3365829626902931285502601 * 124616899850712781806680346378592147146768955417211 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH3) = N3.frac (2438861735704570375677308937868067890193428626429175051733091859286028585) (419439253530324555799351493277505862626232973004689942354169263107780665811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419439253530324555799351493277505862626232973004689942354169263107780665811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2097196267651622778996757466387529313131164865023449711770846315538903329055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 419439253530324555799351493277505862626232973004689942354169263107780665811 + (2438861735704570375677308937868067890193428626429175051733091859286028585 : Int) * 5) * (2097196267651622778996757466387529313131164865023449711770846315538903329055 : Int) = (431633562208847407677738037966846202077200116136835817612834722404210808736 : Int) * 5 * 419439253530324555799351493277505862626232973004689942354169263107780665811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH3)) = N3.frac (431633562208847407677738037966846202077200116136835817612834722404210808736) (2097196267651622778996757466387529313131164865023449711770846315538903329055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2097196267651622778996757466387529313131164865023449711770846315538903329055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2097196267651622778996757466387529313131164865023449711770846315538903329055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431633562208847407677738037966846202077200116136835817612834722404210808736 : Int) * 2097196267651622778996757466387529313131164865023449711770846315538903329055 = (431633562208847407677738037966846202077200116136835817612834722404210808736 : Int) * 2097196267651622778996757466387529313131164865023449711770846315538903329055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH3)) = q11EdgeS000G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 2 3 q11EdgeS000G016082P08LogH3 q11EdgeS000G016082P08LogH2 q11EdgeS000G016082P08LogH3_exact hBridge32
theorem q11EdgeS000G016082P08LogH1_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 1 5 = q11EdgeS000G016082P08LogH1 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH1 = N3.frac (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727) (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH2 = N3.frac (431633562208847407677738037966846202077200116136835817612834722404210808736) (2097196267651622778996757466387529313131164865023449711770846315538903329055) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2097196267651622778996757466387529313131164865023449711770846315538903329055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (431633562208847407677738037966846202077200116136835817612834722404210808736 : Int) * (7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055 : Int) = (57316583991864700416013298396490503397877890294078951570959757619510686200117011479561988087768224 : Int) * 3365829626902931285502601 * 2097196267651622778996757466387529313131164865023449711770846315538903329055 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH2) = N3.frac (57316583991864700416013298396490503397877890294078951570959757619510686200117011479561988087768224) (7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055 + (57316583991864700416013298396490503397877890294078951570959757619510686200117011479561988087768224 : Int) * 3) * (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 : Int) = (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727 : Int) * 3 * 7058805331092081518425673467796631849385490976630746910030987047641565718296142162860577337761372055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH2)) = N3.frac (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727) (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727 : Int) * 21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 = (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727 : Int) * 21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH2)) = q11EdgeS000G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 1 4 q11EdgeS000G016082P08LogH2 q11EdgeS000G016082P08LogH1 q11EdgeS000G016082P08LogH2_exact hBridge32
theorem q11EdgeS000G016082P08LogH0_exact : hsum (q11EdgeS000G016082P08LogY ^ 2) 0 6 = q11EdgeS000G016082P08LogH0 := by
  have hBridge1 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt2 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge6 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge8 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P08LogH0 = N3.frac (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636) (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P08LogH1 = N3.frac (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727) (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165) := rfl
  have hInt19 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132789914895755652393609 : Int) * (7230755083067675619673713362986103359579124647512983764743866320500097776896493197299263302024676727 : Int) * (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) = (320057117370869746149353105949363774006834454343105276495525621587733012121050349108115330822010292525561476243247328612581 : Int) * 3365829626902931285502601 * 21176415993276244555277020403389895548156472929892240730092961142924697154888426488581732013284116165 := rfl
  have hBridge23 : ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH1) = N3.frac (320057117370869746149353105949363774006834454343105276495525621587733012121050349108115330822010292525561476243247328612581) (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 + (320057117370869746149353105949363774006834454343105276495525621587733012121050349108115330822010292525561476243247328612581 : Int) * 1) * (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) = (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636 : Int) * 1 * 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH1)) = N3.frac (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636) (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636 : Int) * 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 = (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636 : Int) * 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P08LogY ^ 2) * q11EdgeS000G016082P08LogH1)) = q11EdgeS000G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 0 5 q11EdgeS000G016082P08LogH1 q11EdgeS000G016082P08LogH0 q11EdgeS000G016082P08LogH1_exact hBridge32
theorem q11EdgeS000G016082P08LogP0_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P08LogP0 := by
  have hBridge1 : q11EdgeS000G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P08LogP1_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P08LogP1 := by
  have hBridge1 : q11EdgeS000G016082P08LogP1 = N3.frac (132789914895755652393609) (3365829626902931285502601) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132789914895755652393609 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP0 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132789914895755652393609 : Int) * 3365829626902931285502601 = (132789914895755652393609 : Int) * 3365829626902931285502601 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP0 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 0 q11EdgeS000G016082P08LogP0 q11EdgeS000G016082P08LogP1 q11EdgeS000G016082P08LogP0_exact hBridge19
theorem q11EdgeS000G016082P08LogP2_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P08LogP2 := by
  have hBridge1 : q11EdgeS000G016082P08LogP2 = N3.frac (17633161498022028895100655314352077011064044881) (11328809077337525618789122398053831558797177765201) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP1 = N3.frac (132789914895755652393609) (3365829626902931285502601) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11328809077337525618789122398053831558797177765201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132789914895755652393609 : Int) * (132789914895755652393609 : Int) * (11328809077337525618789122398053831558797177765201 : Int) = (17633161498022028895100655314352077011064044881 : Int) * 3365829626902931285502601 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP1 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (17633161498022028895100655314352077011064044881) (11328809077337525618789122398053831558797177765201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11328809077337525618789122398053831558797177765201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11328809077337525618789122398053831558797177765201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17633161498022028895100655314352077011064044881 : Int) * 11328809077337525618789122398053831558797177765201 = (17633161498022028895100655314352077011064044881 : Int) * 11328809077337525618789122398053831558797177765201 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP1 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 1 q11EdgeS000G016082P08LogP1 q11EdgeS000G016082P08LogP2 q11EdgeS000G016082P08LogP1_exact hBridge19
theorem q11EdgeS000G016082P08LogP3_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P08LogP3 := by
  have hBridge1 : q11EdgeS000G016082P08LogP3 = N3.frac (2341506014665460468508521307905135150126955106466821650385325053565529) (38130841230029505072668317570682351147839361182244540214015387555252787801) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP2 = N3.frac (17633161498022028895100655314352077011064044881) (11328809077337525618789122398053831558797177765201) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (11328809077337525618789122398053831558797177765201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38130841230029505072668317570682351147839361182244540214015387555252787801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17633161498022028895100655314352077011064044881 : Int) * (132789914895755652393609 : Int) * (38130841230029505072668317570682351147839361182244540214015387555252787801 : Int) = (2341506014665460468508521307905135150126955106466821650385325053565529 : Int) * 11328809077337525618789122398053831558797177765201 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP2 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (2341506014665460468508521307905135150126955106466821650385325053565529) (38130841230029505072668317570682351147839361182244540214015387555252787801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38130841230029505072668317570682351147839361182244540214015387555252787801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38130841230029505072668317570682351147839361182244540214015387555252787801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2341506014665460468508521307905135150126955106466821650385325053565529 : Int) * 38130841230029505072668317570682351147839361182244540214015387555252787801 = (2341506014665460468508521307905135150126955106466821650385325053565529 : Int) * 38130841230029505072668317570682351147839361182244540214015387555252787801 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP2 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 2 q11EdgeS000G016082P08LogP2 q11EdgeS000G016082P08LogP3 q11EdgeS000G016082P08LogP2_exact hBridge19
theorem q11EdgeS000G016082P08LogP4_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P08LogP4 := by
  have hBridge1 : q11EdgeS000G016082P08LogP4 = N3.frac (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161) (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP3 = N3.frac (2341506014665460468508521307905135150126955106466821650385325053565529) (38130841230029505072668317570682351147839361182244540214015387555252787801) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (38130841230029505072668317570682351147839361182244540214015387555252787801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2341506014665460468508521307905135150126955106466821650385325053565529 : Int) * (132789914895755652393609 : Int) * (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 : Int) = (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161 : Int) * 38130841230029505072668317570682351147839361182244540214015387555252787801 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP3 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161) (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161 : Int) * 128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 = (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161 : Int) * 128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP3 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 3 q11EdgeS000G016082P08LogP3 q11EdgeS000G016082P08LogP4 q11EdgeS000G016082P08LogP3_exact hBridge19
theorem q11EdgeS000G016082P08LogP5_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P08LogP5 := by
  have hBridge1 : q11EdgeS000G016082P08LogP5 = N3.frac (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049) (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP4 = N3.frac (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161) (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310928384415326482133865197519423618011363111702910986282243297034934086849548763128782304161 : Int) * (132789914895755652393609 : Int) * (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 : Int) = (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049 : Int) * 128341915110765118516830426687211488170645290484195398364199764502573922150838948415646860686570401 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP4 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049) (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049 : Int) * 431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 = (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049 : Int) * 431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP4 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 4 q11EdgeS000G016082P08LogP4 q11EdgeS000G016082P08LogP5 q11EdgeS000G016082P08LogP4_exact hBridge19
theorem q11EdgeS000G016082P08LogP6_exact : (q11EdgeS000G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P08LogP6 := by
  have hBridge1 : q11EdgeS000G016082P08LogP6 = N3.frac (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841) (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601) := rfl
  have hBridge2 : q11EdgeS000G016082P08LogP5 = N3.frac (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049) (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001) := rfl
  have hBridge3 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hInt4 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge8 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge10 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge9.trans hBridge8
  have hInt11 : (431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41288153705186001674120118324216288155646390772192261812098750989830343346144662840242922307241024090155741930507049 : Int) * (132789914895755652393609 : Int) * (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 : Int) = (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841 : Int) * 431977020253274237826177870434202112839766113613182989169242822023707343202562996505975097020675896359093548245826255113001 * 3365829626902931285502601 := rfl
  have hBridge15 : (q11EdgeS000G016082P08LogP5 * (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841) (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841 : Int) * 1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 = (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841 : Int) * 1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 := rfl
  have hBridge19 : (q11EdgeS000G016082P08LogP5 * (q11EdgeS000G016082P08LogY ^ 2)) = q11EdgeS000G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08LogY ^ 2) 5 q11EdgeS000G016082P08LogP5 q11EdgeS000G016082P08LogP6 q11EdgeS000G016082P08LogP5_exact hBridge19
def q11EdgeS000G016082P08LogPositive : QI := ⟨((319455832445 : Rat) / 1099511627776), ((319455835877 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P08LogPositive_exact : logPos q11EdgeS000G016082P08LogArgument q11EdgeS000G016082P08LogK = q11EdgeS000G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P08LogArgument q11EdgeS000G016082P08LogK q11EdgeS000G016082P08LogDown q11EdgeS000G016082P08LogUp q11EdgeS000G016082P08LogY q11EdgeS000G016082P08LogH0 q11EdgeS000G016082P08LogP6 q11EdgeS000G016082P08LogPositive
    q11EdgeS000G016082P08LogDown_exact q11EdgeS000G016082P08LogUp_exact q11EdgeS000G016082P08LogY_exact q11EdgeS000G016082P08LogH0_exact q11EdgeS000G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08LogDown = N3.frac (735108122173) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P08LogUp = N3.frac (367554061087) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P08LogY = N3.frac (-364403505603) (1834619749949) := rfl
  have hBridge7 : q11EdgeS000G016082P08LogH0 = N3.frac (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636) (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055) := rfl
  have hBridge8 : q11EdgeS000G016082P08LogP6 = N3.frac (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841) (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735108122173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735108122172 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834619749949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834619749948 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364403505603 : Int) * 1 < (0 : Int) * 1834619749949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364403505602 rfl
  have hBridge16 : q11EdgeS000G016082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P08LogY) = N3.frac (364403505603) (1834619749949) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364403505603) (1834619749949))
  have hInt18 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364403505603 : Int) * (24078793231300952826589135979830479980193970703068169680803880832891636888262015156936745666959184592275706629763691359827636 : Int) * (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) = (-8774396664175855238323212900405085206452792932122319619569771710632771909503628725172870323966347194543651731379877551006912644240244508 : Int) * 1834619749949 * 23758736113930083080439782873881116206187136248725064404308355211303903876140964807828630336137174299750145153520444031215055 := rfl
  have hBridge22 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0) = N3.frac (-8774396664175855238323212900405085206452792932122319619569771710632771909503628725172870323966347194543651731379877551006912644240244508) (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8774396664175855238323212900405085206452792932122319619569771710632771909503628725172870323966347194543651731379877551006912644240244508 : Int) * (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) = (-17548793328351710476646425800810170412905585864244639239139543421265543819007257450345740647932694389087303462759755102013825288480489016 : Int) * 1 * 43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) = N3.frac (-17548793328351710476646425800810170412905585864244639239139543421265543819007257450345740647932694389087303462759755102013825288480489016) (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2667465663324811631592156165208016966013457026687183351079122548546440149160519478335158295785689258465280859108197288513137114543938339619084906892403664554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364403505603 : Int) * (5482650416714527574626758140561620070361757084407163249741760477750028328404523861880659155201842471796913479014220658710977793115897049841 : Int) * (2667465663324811631592156165208016966013457026687183351079122548546440149160519478335158295785689258465280859108197288513137114543938339619084906892403664554349 : Int) = (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 1834619749949 * 1453961052909718019382791330027129231463272221664358641284661216174064337411279236224909023699957235647320747596994225446762916425446334782334415601 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) = N3.frac (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123) (2667465663324811631592156165208016966013457026687183351079122548546440149160519478335158295785689258465280859108197288513137114543938339619084906892403664554349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834619749949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364403505603 : Int) * (-364403505603 : Int) * (3365829626902931285502601 : Int) = (132789914895755652393609 : Int) * 1834619749949 * 1834619749949 := rfl
  have hBridge37 : (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) = N3.frac (132789914895755652393609) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P08LogY ^ 2) = (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogY) := pow_two q11EdgeS000G016082P08LogY
  have hBridge39 : (q11EdgeS000G016082P08LogY ^ 2) = N3.frac (132789914895755652393609) (3365829626902931285502601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365829626902931285502601 - (132789914895755652393609 : Int) * 1) * (3365829626902931285502601 : Int) = (3233039712007175633108992 : Int) * 1 * 3365829626902931285502601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2)) = N3.frac (3233039712007175633108992) (3365829626902931285502601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2667465663324811631592156165208016966013457026687183351079122548546440149160519478335158295785689258465280859108197288513137114543938339619084906892403664554349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365829626902931285502601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2562227853428242129728426988602117906211318572895001720731895832304308589934589623053888435523306464398578022839198047450747762014123117275406295626124422545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233039712007175633108992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 3365829626902931285502601 * (2562227853428242129728426988602117906211318572895001720731895832304308589934589623053888435523306464398578022839198047450747762014123117275406295626124422545408 : Int) = (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 2667465663324811631592156165208016966013457026687183351079122548546440149160519478335158295785689258465280859108197288513137114543938339619084906892403664554349 * (3233039712007175633108992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))) = N3.frac (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123) (2562227853428242129728426988602117906211318572895001720731895832304308589934589623053888435523306464398578022839198047450747762014123117275406295626124422545408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2562227853428242129728426988602117906211318572895001720731895832304308589934589623053888435523306464398578022839198047450747762014123117275406295626124422545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * (1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 : Int) = (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 1 * 2562227853428242129728426988602117906211318572895001720731895832304308589934589623053888435523306464398578022839198047450747762014123117275406295626124422545408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2)))) = N3.frac (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123) (1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G016082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G016082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G016082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367554061087 : Int) * 1099511627776 - (735108122173 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735108122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735108122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735108122173 : Int) = (1 : Int) * 1099511627776 * (735108122173 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) / q11EdgeS000G016082P08LogDown) = N3.frac (1) (735108122173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17548793328351710476646425800810170412905585864244639239139543421265543819007257450345740647932694389087303462759755102013825288480489016 : Int) * 1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 - (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195) * (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) = (-28367972974068166339835805688373523423428064214306094399311396925789934032356385668042583083705902424450862596422411814378115379520686647113829775996537050167701 : Int) * 43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 * 1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) = N3.frac (-28367972974068166339835805688373523423428064214306094399311396925789934032356385668042583083705902424450862596422411814378115379520686647113829775996537050167701) (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28367972974068166339835805688373523423428064214306094399311396925789934032356385668042583083705902424450862596422411814378115379520686647113829775996537050167701 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) * (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Int) = (1952367293474232822528058239555242689603334587155449036755626290250304219335768633760359868002234519115639223368171910946198732450627024066090523418816078713068365450348440699 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogK : Rat) * L2.lo)) = N3.frac (1952367293474232822528058239555242689603334587155449036755626290250304219335768633760359868002234519115639223368171910946198732450627024066090523418816078713068365450348440699) (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17548793328351710476646425800810170412905585864244639239139543421265543819007257450345740647932694389087303462759755102013825288480489016 : Int) * 1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 + (1997897031846522633891999860707872180876827801944690657210607302556866404803166635153375976579927849767369930428064780723264146991317365430106013759123 : Int) * 43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195) * (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) = (-28367972754299492836718315960253538745562124317855036185395424632623130751101081139694253216834545000658799122011719467290989499961630478068919578684875536664171 : Int) * 43588246508442684996705230109031626017348055431336371527481115276053839187493268722814170624927138532371040474728131245607213754744282195 * 1281113926714121064864213494301058953105659286447500860365947916152154294967294811526944217761653232199289011419599023725373881007061558637703147813062211272704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) = N3.frac (-28367972754299492836718315960253538745562124317855036185395424632623130751101081139694253216834545000658799122011719467290989499961630478068919578684875536664171) (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735108122173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28367972754299492836718315960253538745562124317855036185395424632623130751101081139694253216834545000658799122011719467290989499961630478068919578684875536664171 : Int) * 735108122173 + (1 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) * (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) = (-28367972754203641268977517230038483984054056299692239320511310769308782229952533427056543494525616206076053039513469198528647285207798169978905853567169248167531 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 * 735108122173 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) / q11EdgeS000G016082P08LogDown)) = N3.frac (-28367972754203641268977517230038483984054056299692239320511310769308782229952533427056543494525616206076053039513469198528647285207798169978905853567169248167531) (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28367972754203641268977517230038483984054056299692239320511310769308782229952533427056543494525616206076053039513469198528647285207798169978905853567169248167531 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720) * (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Int) = (1952367314442147887428337258367833870208416112652924977576405844353751594606991642524093548288974577347831404849135955862392598221059155207735905907520396542700521167217644421 : Int) * 70461265969276658567531742186558242420811260754612547320127135388368486223201214633981931976890927770960895628077946304895563455388385725073673129718421619998720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) / q11EdgeS000G016082P08LogDown)) + ((q11EdgeS000G016082P08LogK : Rat) * L2.hi)) = N3.frac (1952367314442147887428337258367833870208416112652924977576405844353751594606991642524093548288974577347831404849135955862392598221059155207735905907520396542700521167217644421) (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319455832445 : Int) * 6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 ≤ (1952367293474232822528058239555242689603334587155449036755626290250304219335768633760359868002234519115639223368171910946198732450627024066090523418816078713068365450348440699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2982714997737231351767280966593701468371010993789519331110600047025531245794098048017509750715810255169312561957134497519279053879589708091954175378062699884253339340897255424 rfl
  have hInt115 : (1952367293474232822528058239555242689603334587155449036755626290250304219335768633760359868002234519115639223368171910946198732450627024066090523418816078713068365450348440699 : Int) * 1099511627776 < ((319455832445 : Int)+1) * 6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3736994967899657015650220691517703181440853931081214628099522575308804674845055874443230527231704066249535058823614471071987907732004084353578921862234772115746660659102744575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogK : Rat) * L2.lo))) = N3.frac (319455832445) 1099511627776 := root129_rdn_cert (319455832445 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319455835877 : Int)-1) * 6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 < (1952367314442147887428337258367833870208416112652924977576405844353751594606991642524093548288974577347831404849135955862392598221059155207735905907520396542700521167217644421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124246974991709833531347657879136680777473633553678298720766695536127388974122292646339968256827892098305046740918116516214606984503550577307973935947247451015706202075037695 rfl
  have hInt119 : (1952367314442147887428337258367833870208416112652924977576405844353751594606991642524093548288974577347831404849135955862392598221059155207735905907520396542700521167217644421 : Int) * 1099511627776 ≤ (319455835877 : Int) * 6719709965636888367417501658111404649811864924870733959210122622334335920639153922460740277947514321418847620780748968591266961611593792445533097240297472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4595462990645178533886154000232267969034391291317055660489355926798208531665031629814400309690686429320542574039830852075052354627090241868225123304350224548984293797924962304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) / q11EdgeS000G016082P08LogDown)) + ((q11EdgeS000G016082P08LogK : Rat) * L2.hi))) = N3.frac (319455835877) 1099511627776 := root129_rup_cert (319455835877 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P08LogPositive.lo = N3.frac (319455832445) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082P08LogPositive.hi = N3.frac (319455835877) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319455832445 : Int) * 1099511627776 = (319455832445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogK : Rat) * L2.lo))) = q11EdgeS000G016082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319455835877 : Int) * 1099511627776 = (319455835877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P08LogY * q11EdgeS000G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P08LogY) * q11EdgeS000G016082P08LogP6) / ((1 : Rat) - (q11EdgeS000G016082P08LogY ^ 2))))) + ((q11EdgeS000G016082P08LogUp - q11EdgeS000G016082P08LogDown) / q11EdgeS000G016082P08LogDown)) + ((q11EdgeS000G016082P08LogK : Rat) * L2.hi))) = q11EdgeS000G016082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P08LogValue : QI := ⟨((319455832445 : Rat) / 1099511627776), ((319455835877 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P08LogValue_exact : logI q11EdgeS000G016082P08LogArgument = q11EdgeS000G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P08LogArgument q11EdgeS000G016082P08LogK q11EdgeS000G016082P08LogPositive q11EdgeS000G016082P08LogValue q11EdgeS000G016082P08LogK_exact q11EdgeS000G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08LogArgument = N3.frac (33439556890556652227503281892939573006089521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (33439556890556652227503281892939573006089521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33439556890556652227503281892939573006089520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P08LogPositive.lo = N3.frac (319455832445) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082P08LogPositive.hi = N3.frac (319455835877) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082P08LogValue.lo = N3.frac (319455832445) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082P08LogValue.hi = N3.frac (319455835877) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319455832445 : Int) * 1099511627776 = (319455832445 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082P08LogPositive.lo = q11EdgeS000G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319455835877 : Int) * 1099511627776 = (319455835877 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082P08LogPositive.hi = q11EdgeS000G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P08AtanMagnitude : Rat := ((5780878616461103672711 : Rat) / 144911394650000000000)
def q11EdgeS000G016082P08AtanReduced : Rat := ((144911394650000000000 : Rat) / 5780878616461103672711)
def q11EdgeS000G016082P08AtanRatio : Rat := ((144911394650000000000 : Rat) / 5780878616461103672711)
def q11EdgeS000G016082P08AtanDown : Rat := ((27561859361 : Rat) / 1099511627776)
def q11EdgeS000G016082P08AtanUp : Rat := ((13780929681 : Rat) / 549755813888)
def q11EdgeS000G016082P08AtanIndex : Nat := 0
theorem q11EdgeS000G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P08AtanArgument = q11EdgeS000G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P08AtanArgument = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (5780878616461103672711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780878616461103672711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P08AtanMagnitude = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5780878616461103672711 : Int) * 144911394650000000000 = (5780878616461103672711 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P08AtanArgument = q11EdgeS000G016082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P08AtanMagnitude = q11EdgeS000G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P08AtanMagnitude = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (5780878616461103672711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5635967221811103672710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (5780878616461103672711 : Int) = (144911394650000000000 : Int) * 1 * (5780878616461103672711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P08AtanMagnitude) = N3.frac (144911394650000000000) (5780878616461103672711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P08AtanReduced = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hInt14 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 5780878616461103672711 = (144911394650000000000 : Int) * 5780878616461103672711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P08AtanMagnitude) = q11EdgeS000G016082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P08AtanIndex_exact : atIdx q11EdgeS000G016082P08AtanReduced = q11EdgeS000G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P08AtanReduced = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5780878616461103672711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5780878616461103672710 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 5780878616461103672711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4621587459261103672710 rfl
  have hBridge13 : q11EdgeS000G016082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P08AtanIndex]
theorem q11EdgeS000G016082P08AtanRatio_exact : (q11EdgeS000G016082P08AtanReduced - (q11EdgeS000G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P08AtanReduced * ((q11EdgeS000G016082P08AtanIndex : Rat) / 4)) = q11EdgeS000G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P08AtanReduced = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 5780878616461103672711) * (5780878616461103672711 : Int) = (144911394650000000000 : Int) * 5780878616461103672711 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P08AtanReduced - ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (5780878616461103672711) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5780878616461103672711 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P08AtanReduced * ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P08AtanReduced * ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (5780878616461103672711 : Int) = (144911394650000000000 : Int) * 5780878616461103672711 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P08AtanReduced - ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P08AtanReduced * ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (5780878616461103672711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P08AtanRatio = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hInt35 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5780878616461103672711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 5780878616461103672711 = (144911394650000000000 : Int) * 5780878616461103672711 := rfl
  have hBridge38 : ((q11EdgeS000G016082P08AtanReduced - ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P08AtanReduced * ((q11EdgeS000G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P08AtanDown_exact : rdn q11EdgeS000G016082P08AtanRatio = q11EdgeS000G016082P08AtanDown := by
  have hBridge1 : q11EdgeS000G016082P08AtanRatio = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hInt2 : 0 < (5780878616461103672711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27561859361 : Int) * 5780878616461103672711 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4998638844298844402329 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((27561859361 : Int)+1) * 5780878616461103672711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782239772162259270381 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P08AtanRatio) = N3.frac (27561859361) 1099511627776 := root129_rdn_cert (27561859361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27561859361 : Int) * 1099511627776 = (27561859361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P08AtanRatio) = q11EdgeS000G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P08AtanUp_exact : rup q11EdgeS000G016082P08AtanRatio = q11EdgeS000G016082P08AtanUp := by
  have hBridge1 : q11EdgeS000G016082P08AtanRatio = N3.frac (144911394650000000000) (5780878616461103672711) := rfl
  have hInt2 : 0 < (5780878616461103672711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27561859362 : Int)-1) * 5780878616461103672711 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4998638844298844402328 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (27561859362 : Int) * 5780878616461103672711 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782239772162259270382 rfl
  have hBridge5 : (rup q11EdgeS000G016082P08AtanRatio) = N3.frac (27561859362) 1099511627776 := root129_rup_cert (27561859362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P08AtanUp = N3.frac (13780929681) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27561859362 : Int) * 549755813888 = (13780929681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P08AtanRatio) = q11EdgeS000G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P08AtanH0 : Rat := ((8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082P08AtanH1 : Rat := ((2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082P08AtanH2 : Rat := ((1223875716228557411134866377260405386753922003612882350267045881018339650693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082P08AtanH3 : Rat := ((144617984126185931062804557465268563300069434926015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082P08AtanH4 : Rat := ((13291347110938001031813047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P08AtanP1 : Rat := ((759656091435543328321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P08AtanP2 : Rat := ((577077377255126565696618897266934400679041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P08AtanP3 : Rat := ((438380344861503958195799370998141630825213410940851919606420161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P08AtanP4 : Rat := ((333018299339655667735535586531021143782735609791468500264363159141432804281896679681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P08AtanP5 : Rat := ((252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P08AtanP6 : Rat := ((192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P08AtanH6_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 6 0 = q11EdgeS000G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P08AtanH5_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 5 1 = q11EdgeS000G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-759656091435543328321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH6)) = q11EdgeS000G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 5 0 q11EdgeS000G016082P08AtanH6 q11EdgeS000G016082P08AtanH5 q11EdgeS000G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_174922161826b4b6 : q11EdgeS000G016082P08AtanH4 = N3.frac (13291347110938001031813047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanH4_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 4 2 = q11EdgeS000G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH4 = N3.frac (13291347110938001031813047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_174922161826b4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-759656091435543328321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-759656091435543328321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH5) = N3.frac (-759656091435543328321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-759656091435543328321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291347110938001031813047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH5)) = N3.frac (13291347110938001031813047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291347110938001031813047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291347110938001031813047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH5)) = q11EdgeS000G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 4 1 q11EdgeS000G016082P08AtanH5 q11EdgeS000G016082P08AtanH4 q11EdgeS000G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_27e22219ed161ade : q11EdgeS000G016082P08AtanH3 = N3.frac (144617984126185931062804557465268563300069434926015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanH3_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 3 3 = q11EdgeS000G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH3 = N3.frac (144617984126185931062804557465268563300069434926015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27e22219ed161ade
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH4 = N3.frac (13291347110938001031813047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_174922161826b4b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-759656091435543328321 : Int) * (13291347110938001031813047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10096852796208262765748710520493663695412404087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH4) = N3.frac (-10096852796208262765748710520493663695412404087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10096852796208262765748710520493663695412404087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144617984126185931062804557465268563300069434926015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH4)) = N3.frac (144617984126185931062804557465268563300069434926015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144617984126185931062804557465268563300069434926015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144617984126185931062804557465268563300069434926015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH4)) = q11EdgeS000G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 3 2 q11EdgeS000G016082P08AtanH4 q11EdgeS000G016082P08AtanH3 q11EdgeS000G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1559e816d90cfb4b : q11EdgeS000G016082P08AtanH2 = N3.frac (1223875716228557411134866377260405386753922003612882350267045881018339650693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanH2_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 2 4 = q11EdgeS000G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH2 = N3.frac (1223875716228557411134866377260405386753922003612882350267045881018339650693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1559e816d90cfb4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH3 = N3.frac (144617984126185931062804557465268563300069434926015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27e22219ed161ade
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-759656091435543328321 : Int) * (144617984126185931062804557465268563300069434926015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-109859932572585853271758150887428942904867384384317542245443295489170815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH3) = N3.frac (-109859932572585853271758150887428942904867384384317542245443295489170815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-109859932572585853271758150887428942904867384384317542245443295489170815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223875716228557411134866377260405386753922003612882350267045881018339650693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH3)) = N3.frac (1223875716228557411134866377260405386753922003612882350267045881018339650693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223875716228557411134866377260405386753922003612882350267045881018339650693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223875716228557411134866377260405386753922003612882350267045881018339650693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH3)) = q11EdgeS000G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 2 3 q11EdgeS000G016082P08AtanH3 q11EdgeS000G016082P08AtanH2 q11EdgeS000G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1d41f6dbce14f99 : q11EdgeS000G016082P08AtanH1 = N3.frac (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanH1_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 1 5 = q11EdgeS000G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH1 = N3.frac (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1d41f6dbce14f99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH2 = N3.frac (1223875716228557411134866377260405386753922003612882350267045881018339650693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1559e816d90cfb4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759656091435543328321 : Int) * (1223875716228557411134866377260405386753922003612882350267045881018339650693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-929724642993062088409226074351081732938420160059970519100748645759549084538891229367073754176453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH2) = N3.frac (-929724642993062088409226074351081732938420160059970519100748645759549084538891229367073754176453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-929724642993062088409226074351081732938420160059970519100748645759549084538891229367073754176453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH2)) = N3.frac (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH2)) = q11EdgeS000G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 1 4 q11EdgeS000G016082P08AtanH2 q11EdgeS000G016082P08AtanH1 q11EdgeS000G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eac989e1042e4ea2 : q11EdgeS000G016082P08AtanH0 = N3.frac (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanH0_exact : hsum (-q11EdgeS000G016082P08AtanDown ^ 2) 0 6 = q11EdgeS000G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge8 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (-759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P08AtanH0 = N3.frac (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac989e1042e4ea2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P08AtanH1 = N3.frac (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1d41f6dbce14f99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759656091435543328321 : Int) * (2466135301845658083077840844551481610633185303161873978769732308388904234192100944047154136657568827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1873414704351286482169237720438396697750259461405602438139895832252053600769629685658428126785672245330216058167715849467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH1) = N3.frac (-1873414704351286482169237720438396697750259461405602438139895832252053600769629685658428126785672245330216058167715849467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1873414704351286482169237720438396697750259461405602438139895832252053600769629685658428126785672245330216058167715849467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH1)) = N3.frac (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P08AtanDown ^ 2)) * q11EdgeS000G016082P08AtanH1)) = q11EdgeS000G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P08AtanDown ^ 2) 0 5 q11EdgeS000G016082P08AtanH1 q11EdgeS000G016082P08AtanH0 q11EdgeS000G016082P08AtanH1_exact hBridge33
theorem q11EdgeS000G016082P08AtanP0_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f0ca7418a49bed6 : q11EdgeS000G016082P08AtanP1 = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP1_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP1 = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f0ca7418a49bed6
  have hBridge2 : q11EdgeS000G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP0 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759656091435543328321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (759656091435543328321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP0 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 0 q11EdgeS000G016082P08AtanP0 q11EdgeS000G016082P08AtanP1 q11EdgeS000G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3139d8be35040e32 : q11EdgeS000G016082P08AtanP2 = N3.frac (577077377255126565696618897266934400679041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP2_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP2 = N3.frac (577077377255126565696618897266934400679041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3139d8be35040e32
  have hBridge2 : q11EdgeS000G016082P08AtanP1 = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f0ca7418a49bed6
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759656091435543328321 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (577077377255126565696618897266934400679041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP1 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (577077377255126565696618897266934400679041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577077377255126565696618897266934400679041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (577077377255126565696618897266934400679041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP1 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 1 q11EdgeS000G016082P08AtanP1 q11EdgeS000G016082P08AtanP2 q11EdgeS000G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d8103f1805326b7 : q11EdgeS000G016082P08AtanP3 = N3.frac (438380344861503958195799370998141630825213410940851919606420161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP3_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP3 = N3.frac (438380344861503958195799370998141630825213410940851919606420161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d8103f1805326b7
  have hBridge2 : q11EdgeS000G016082P08AtanP2 = N3.frac (577077377255126565696618897266934400679041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3139d8be35040e32
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577077377255126565696618897266934400679041 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (438380344861503958195799370998141630825213410940851919606420161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP2 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (438380344861503958195799370998141630825213410940851919606420161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (438380344861503958195799370998141630825213410940851919606420161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (438380344861503958195799370998141630825213410940851919606420161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP2 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 2 q11EdgeS000G016082P08AtanP2 q11EdgeS000G016082P08AtanP3 q11EdgeS000G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6aa812e00e286bb9 : q11EdgeS000G016082P08AtanP4 = N3.frac (333018299339655667735535586531021143782735609791468500264363159141432804281896679681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP4_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP4 = N3.frac (333018299339655667735535586531021143782735609791468500264363159141432804281896679681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6aa812e00e286bb9
  have hBridge2 : q11EdgeS000G016082P08AtanP3 = N3.frac (438380344861503958195799370998141630825213410940851919606420161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d8103f1805326b7
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (438380344861503958195799370998141630825213410940851919606420161 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (333018299339655667735535586531021143782735609791468500264363159141432804281896679681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP3 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (333018299339655667735535586531021143782735609791468500264363159141432804281896679681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333018299339655667735535586531021143782735609791468500264363159141432804281896679681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (333018299339655667735535586531021143782735609791468500264363159141432804281896679681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP3 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 3 q11EdgeS000G016082P08AtanP3 q11EdgeS000G016082P08AtanP4 q11EdgeS000G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91105f100e53b76e : q11EdgeS000G016082P08AtanP5 = N3.frac (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP5_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP5 = N3.frac (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91105f100e53b76e
  have hBridge2 : q11EdgeS000G016082P08AtanP4 = N3.frac (333018299339655667735535586531021143782735609791468500264363159141432804281896679681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6aa812e00e286bb9
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333018299339655667735535586531021143782735609791468500264363159141432804281896679681 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP4 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP4 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 4 q11EdgeS000G016082P08AtanP4 q11EdgeS000G016082P08AtanP5 q11EdgeS000G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93f439909fd4586b : q11EdgeS000G016082P08AtanP6 = N3.frac (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanP6_exact : (q11EdgeS000G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P08AtanP6 = N3.frac (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93f439909fd4586b
  have hBridge2 : q11EdgeS000G016082P08AtanP5 = N3.frac (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91105f100e53b76e
  have hBridge3 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27561859361 : Int) * (27561859361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (759656091435543328321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P08AtanDown ^ 2) = (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanDown) := pow_two q11EdgeS000G016082P08AtanDown
  have hBridge10 : (q11EdgeS000G016082P08AtanDown ^ 2) = N3.frac (759656091435543328321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252979379652874604324164491443174634887601734098645249647402291433162758957867534102057447165901552545601 : Int) * (759656091435543328321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P08AtanP5 * (q11EdgeS000G016082P08AtanDown ^ 2)) = N3.frac (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P08AtanP5 * (q11EdgeS000G016082P08AtanDown ^ 2)) = q11EdgeS000G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P08AtanDown ^ 2) 5 q11EdgeS000G016082P08AtanP5 q11EdgeS000G016082P08AtanP6 q11EdgeS000G016082P08AtanP5_exact hBridge19
def q11EdgeS000G016082P08AtanSeries : QI := ⟨((3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Rat) / (45045 * 2 ^ 520)), ((3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P08AtanShifted : QI := ⟨((3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Rat) / (45045 * 2 ^ 520)), ((3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P08AtanPositive : QI := ⟨((4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082P08AtanValue : QI := ⟨((849776368841 : Rat) / 549755813888), ((424888184421 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_74761e5118455eba : q11EdgeS000G016082P08AtanSeries.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d895259708ebd1f : q11EdgeS000G016082P08AtanSeries.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanSeries_exact : atser q11EdgeS000G016082P08AtanRatio = q11EdgeS000G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P08AtanRatio q11EdgeS000G016082P08AtanDown q11EdgeS000G016082P08AtanUp q11EdgeS000G016082P08AtanH0 q11EdgeS000G016082P08AtanP6 q11EdgeS000G016082P08AtanSeries
    q11EdgeS000G016082P08AtanDown_exact q11EdgeS000G016082P08AtanUp_exact q11EdgeS000G016082P08AtanH0_exact q11EdgeS000G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08AtanDown = N3.frac (27561859361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P08AtanUp = N3.frac (13780929681) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P08AtanH0 = N3.frac (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac989e1042e4ea2
  have hBridge7 : q11EdgeS000G016082P08AtanP6 = N3.frac (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93f439909fd4586b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27561859361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27561859361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27561859361 : Int) * (8945622412866786976675590693269997747854680312691853869520094774581091956687585109706062720988891913680074274827402348698373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (246557986840043859479079018009508167127157438244028379682076496740395054200031524208436256764940821768080359110826926083785638035519653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) = N3.frac (246557986840043859479079018009508167127157438244028379682076496740395054200031524208436256764940821768080359110826926083785638035519653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27561859361 : Int) * (192177326760891139844661365213327533179712362807588281749679941983044754939150617803994838582926872530203725762023329667265921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) = N3.frac (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat)) = N3.frac (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((246557986840043859479079018009508167127157438244028379682076496740395054200031524208436256764940821768080359110826926083785638035519653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) - ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat))) = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((246557986840043859479079018009508167127157438244028379682076496740395054200031524208436256764940821768080359110826926083785638035519653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5296764452556623271429539934679991232328293282135755325176321567699318982201579440709968404992526996425049314131099567090122239990136481 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3874914112200728698228278671667285894351915272981532462229101445073112951879454295079951525526780673079238760562275205727310960193016157805749602785426553106729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) + ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat))) = N3.frac (3874914112200728698228278671667285894351915272981532462229101445073112951879454295079951525526780673079238760562275205727310960193016157805749602785426553106729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13780929681 : Int) * 1099511627776 - (27561859361 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P08AtanUp - q11EdgeS000G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3874914112200728698228278671667285894351915272981532462229101445073112951879454295079951525526780673079238760562275205727310960193016157805749602785426553106729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) + ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P08AtanUp - q11EdgeS000G016082P08AtanDown)) = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P08AtanSeries.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74761e5118455eba
  have hBridge52 : q11EdgeS000G016082P08AtanSeries.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d895259708ebd1f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) - ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat))) = q11EdgeS000G016082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanH0) + ((q11EdgeS000G016082P08AtanDown * q11EdgeS000G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P08AtanUp - q11EdgeS000G016082P08AtanDown)) = q11EdgeS000G016082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_41cfc3dae47de627 : q11EdgeS000G016082P08AtanShifted.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fb1356a2a7d1543 : q11EdgeS000G016082P08AtanShifted.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanShifted_exact : atanS q11EdgeS000G016082P08AtanReduced = q11EdgeS000G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P08AtanReduced q11EdgeS000G016082P08AtanRatio q11EdgeS000G016082P08AtanIndex q11EdgeS000G016082P08AtanSeries q11EdgeS000G016082P08AtanShifted
    q11EdgeS000G016082P08AtanIndex_exact q11EdgeS000G016082P08AtanRatio_exact q11EdgeS000G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08AtanSeries.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74761e5118455eba
  have hBridge5 : q11EdgeS000G016082P08AtanSeries.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d895259708ebd1f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P08AtanSeries.lo) = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P08AtanSeries.hi) = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P08AtanShifted.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41cfc3dae47de627
  have hBridge17 : q11EdgeS000G016082P08AtanShifted.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb1356a2a7d1543
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P08AtanSeries.lo) = q11EdgeS000G016082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P08AtanSeries.hi) = q11EdgeS000G016082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dc2279de2f7da86d : q11EdgeS000G016082P08AtanPositive.lo = N3.frac (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_472efb0fd6f0a7e6 : q11EdgeS000G016082P08AtanPositive.hi = N3.frac (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P08AtanPositive_exact : atanP q11EdgeS000G016082P08AtanMagnitude = q11EdgeS000G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P08AtanMagnitude q11EdgeS000G016082P08AtanReduced q11EdgeS000G016082P08AtanShifted q11EdgeS000G016082P08AtanPositive
    q11EdgeS000G016082P08AtanReduced_exact q11EdgeS000G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08AtanMagnitude = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (5780878616461103672711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5635967221811103672710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P08AtanShifted.lo = N3.frac (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41cfc3dae47de627
  have hBridge24 : q11EdgeS000G016082P08AtanShifted.hi = N3.frac (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb1356a2a7d1543
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3874914112341347861677262541729869941567948449223978065565445070563563677125779165055087867885099861491733756403169609839674721521341611870223143597048394084649 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P08AtanShifted.hi) = N3.frac (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3874914112200728698191572094011068495080908561234200122989066372627912167475982386615795244980123727555118679515676993642085368446087637805815055662294907293399 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P08AtanShifted.lo) = N3.frac (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P08AtanPositive.lo = N3.frac (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc2279de2f7da86d
  have hBridge46 : q11EdgeS000G016082P08AtanPositive.hi = N3.frac (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472efb0fd6f0a7e6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P08AtanShifted.hi) = q11EdgeS000G016082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P08AtanShifted.lo) = q11EdgeS000G016082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P08AtanValue_exact : atanI q11EdgeS000G016082P08AtanArgument = q11EdgeS000G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P08AtanArgument q11EdgeS000G016082P08AtanMagnitude q11EdgeS000G016082P08AtanPositive q11EdgeS000G016082P08AtanValue
    q11EdgeS000G016082P08AtanMagnitude_exact q11EdgeS000G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08AtanArgument = N3.frac (5780878616461103672711) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (5780878616461103672711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780878616461103672711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P08AtanPositive.lo = N3.frac (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc2279de2f7da86d
  have hBridge10 : q11EdgeS000G016082P08AtanPositive.hi = N3.frac (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472efb0fd6f0a7e6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699552737682 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 155749624463016200603443714913605832803738617372418740653062579968417139444545692793134240831413953342131270602489988455247536124607393937907853786337654720112748749737951232 rfl
  have hInt13 : (4558366474347698067221757754852218829768455905414406970178069063933698623152503929821054993329400461830772450229112214153353316817811943147006403054531727650019444120989749307 : Int) * 1099511627776 < ((1699552737682 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2793247974190618010091438882958378243428234201907778328192434613549389797736425613701203785344993101835102543128028879516956290297580756663835816718931183679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P08AtanPositive.lo) = N3.frac (1699552737682) 1099511627776 := root129_rdn_cert (1699552737682 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699552737684 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155749641445094678068222513169565074644357943014439598651826513143399118702786319110734996511103731856467700137495183846749829539628055179184884952815101625878453218101428223 rfl
  have hInt17 : (4558366474350380164928719433819127470306012347517341451536714178463747746727051331148890545633579551874913586864348585523096094335928457585446983190036861800383242124394999749 : Int) * 1099511627776 ≤ (1699552737684 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2793247957208539532626660084702419001587614876265757470193670680374407818478184987383603029665303323320766113593023684125453996882560095422558785552453736774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082P08AtanPositive.hi) = N3.frac (1699552737684) 1099511627776 := root129_rup_cert (1699552737684 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P08AtanValue.lo = N3.frac (849776368841) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G016082P08AtanValue.hi = N3.frac (424888184421) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699552737682 : Int) * 549755813888 = (849776368841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P08AtanPositive.lo) = q11EdgeS000G016082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699552737684 : Int) * 274877906944 = (424888184421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P08AtanPositive.hi) = q11EdgeS000G016082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P08 : EV := ⟨⟨((-259283019639 : Rat) / 274877906944), ((-1037132076571 : Rat) / 1099511627776)⟩, ⟨((319455832445 : Rat) / 2199023255552), ((319455835877 : Rat) / 2199023255552)⟩, ⟨((849776368841 : Rat) / 549755813888), ((424888184421 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G016082P08AtU_exact : edge q11EdgeS000G016082P08U q11EdgeS000G016082Y = q11EdgeS000G016082P08 := by
  refine q11Edge082_exact q11EdgeS000G016082P08U q11EdgeS000G016082Y q11EdgeS000G016082P08LogArgument q11EdgeS000G016082P08AtanArgument q11EdgeS000G016082P08LogValue q11EdgeS000G016082P08AtanValue q11EdgeS000G016082P08
    q11EdgeS000G016082P08LogArgument_exact q11EdgeS000G016082P08AtanArgument_exact q11EdgeS000G016082P08LogValue_exact q11EdgeS000G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P08U = N3.frac (5780878616461103672711) (5000800873831521445000) := rfl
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
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (5780878616461103672711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780878616461103672711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P08LogValue.lo = N3.frac (319455832445) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082P08LogValue.hi = N3.frac (319455835877) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319455832445 : Int) * (2199023255552 : Int) = (319455832445 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) = N3.frac (319455832445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319455835877 : Int) * (2199023255552 : Int) = (319455835877 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) = N3.frac (319455835877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P08AtanValue.lo = N3.frac (849776368841) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G016082P08AtanValue.hi = N3.frac (424888184421) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319455832445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879567423107 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879567423107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5780878616461103672711 : Int) * (-1879567423107 : Int) * (10996877417940278691941203312640000 : Int) = (-10865551124436156021814587786733077 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10865551124436156021814587786733077) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (849776368841 : Int) * (4295655241382921364039532544 : Int) = (192409810545878303282265625 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.lo) = N3.frac (192409810545878303282265625) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10865551124436156021814587786733077 : Int) * 4295655241382921364039532544 + (192409810545878303282265625 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-10372982009438707565411987786733077 : Int) * 10996877417940278691941203312640000 * 4295655241382921364039532544 := rfl
  have hBridge57 : ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.lo)) = N3.frac (-10372982009438707565411987786733077) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319455835877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879567419675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879567419675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439875096717611147677648132505600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5780878616461103672711 : Int) * (-1879567419675 : Int) * (439875096717611147677648132505600 : Int) = (-434622044183847224404803199279557 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (-434622044183847224404803199279557) (439875096717611147677648132505600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (424888184421 : Int) * (2147827620691460682019766272 : Int) = (96204905273052363668203125 : Int) * 1000160174766304289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.hi) = N3.frac (96204905273052363668203125) (2147827620691460682019766272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439875096717611147677648132505600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439875096717611147677648132505600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434622044183847224404803199279557 : Int) * 2147827620691460682019766272 + (96204905273052363668203125 : Int) * 439875096717611147677648132505600) * (439875096717611147677648132505600 : Int) = (-414919279583926100325555199279557 : Int) * 439875096717611147677648132505600 * 2147827620691460682019766272 := rfl
  have hBridge77 : ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.hi)) = N3.frac (-414919279583926100325555199279557) (439875096717611147677648132505600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1037132078556 : Int) * 10996877417940278691941203312640000 ≤ (-10372982009438707565411987786733077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4822812699116310723398878256693248 rfl
  have hInt80 : (-10372982009438707565411987786733077 : Int) * 1099511627776 < ((-1037132078556 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6174064718823967968542325055946751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.lo))) = N3.frac (-1037132078556) 1099511627776 := root129_rdn_cert (-1037132078556 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439875096717611147677648132505600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1037132076571 : Int)-1) * 439875096717611147677648132505600 < (-414919279583926100325555199279557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77560100292282243864961868627967 rfl
  have hInt84 : (-414919279583926100325555199279557 : Int) * 1099511627776 ≤ (-1037132076571 : Int) * 439875096717611147677648132505600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362314996425328903812686263877632 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.hi))) = N3.frac (-1037132076571) 1099511627776 := root129_rup_cert (-1037132076571 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P08.g.lo = N3.frac (-259283019639) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1037132078556 : Int) * 274877906944 = (-259283019639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.lo))) = q11EdgeS000G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P08.g.hi = N3.frac (-1037132076571) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1037132076571 : Int) * 1099511627776 = (-1037132076571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P08AtanValue.hi))) = q11EdgeS000G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P08.l.lo = N3.frac (319455832445) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319455832445 : Int) * 2199023255552 = (319455832445 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.lo) = q11EdgeS000G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P08.l.hi = N3.frac (319455835877) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319455835877 : Int) * 2199023255552 = (319455835877 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P08LogValue.hi) = q11EdgeS000G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P08.a.lo = N3.frac (849776368841) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849776368841 : Int) * 549755813888 = (849776368841 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G016082P08AtanValue.lo = q11EdgeS000G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P08.a.hi = N3.frac (424888184421) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424888184421 : Int) * 274877906944 = (424888184421 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G016082P08AtanValue.hi = q11EdgeS000G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P08_exact : edge (q11EdgeS000G016082X - pinnedEdge 8) q11EdgeS000G016082Y = q11EdgeS000G016082P08 := by
  rw [q11EdgeS000G016082P08U_exact]
  exact q11EdgeS000G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
