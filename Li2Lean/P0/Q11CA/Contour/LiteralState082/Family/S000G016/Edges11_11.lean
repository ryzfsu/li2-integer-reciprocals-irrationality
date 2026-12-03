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
def q11EdgeS000G016082F02U : Rat := ((24533881893329309091461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082F02LogArgument : Rat := ((601932360068131132210121562109064869263114521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082F02AtanArgument : Rat := ((24533881893329309091461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082F02U_exact : q11EdgeS000G016082X + frequencyEdge 2 = q11EdgeS000G016082F02U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 2 + (5 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (24533881893329309091461 : Int) * 5000800873831521445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G016082X + frequencyEdge 2) = N3.frac (24533881893329309091461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082F02U = N3.frac (24533881893329309091461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24533881893329309091461 : Int) * 5000800873831521445000 = (24533881893329309091461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X + frequencyEdge 2) = q11EdgeS000G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082F02LogArgument_exact : q11EdgeS000G016082F02U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082F02LogArgument := by
  have hBridge1 : q11EdgeS000G016082F02U = N3.frac (24533881893329309091461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24533881893329309091461 : Int) * (24533881893329309091461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (601911360755831724161499062109064869263114521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082F02U * q11EdgeS000G016082F02U) = N3.frac (601911360755831724161499062109064869263114521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02U ^ 2) = (q11EdgeS000G016082F02U * q11EdgeS000G016082F02U) := pow_two q11EdgeS000G016082F02U
  have hBridge8 : (q11EdgeS000G016082F02U ^ 2) = N3.frac (601911360755831724161499062109064869263114521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601911360755831724161499062109064869263114521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082F02U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082F02LogArgument = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 = (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082F02U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082F02AtanArgument_exact : q11EdgeS000G016082F02U / q11EdgeS000G016082Y = q11EdgeS000G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G016082F02U = N3.frac (24533881893329309091461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24533881893329309091461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (24533881893329309091461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082F02U / q11EdgeS000G016082Y) = N3.frac (24533881893329309091461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082F02AtanArgument = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24533881893329309091461 : Int) * 144911394650000000000 = (24533881893329309091461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082F02U / q11EdgeS000G016082Y) = q11EdgeS000G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082F02LogK : Int := 5
def q11EdgeS000G016082F02LogDown : Rat := ((827024578131 : Rat) / 1099511627776)
def q11EdgeS000G016082F02LogUp : Rat := ((206756144533 : Rat) / 274877906944)
def q11EdgeS000G016082F02LogY : Rat := ((-272487049645 : Rat) / 1926536205907)
theorem q11EdgeS000G016082F02LogK_exact : logRed q11EdgeS000G016082F02LogArgument = q11EdgeS000G016082F02LogK := by
  have hBridge1 : q11EdgeS000G016082F02LogArgument = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1050504258519700428298921954256744914267881 : Int) * 601932360068131132210121562109064869263114521 + (-25285199553120699217974661344937695983266583 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082F02LogArgument.num = (601932360068131132210121562109064869263114521 : Int) ∧ q11EdgeS000G016082F02LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (1050504258519700428298921954256744914267881) (-25285199553120699217974661344937695983266583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601932360068131132210121562109064869263114521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601932360068131132210121562109064869263114521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601932360068131132210121562109064869263114521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400128150075425735453437934135918208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601932360068131132210121562109064869263114521 : Int) * 1 * (400128150075425735453437934135918208400000000 : Int) = (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082F02LogArgument / pow2z (4 : Int)) = N3.frac (601932360068131132210121562109064869263114521) (400128150075425735453437934135918208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400128150075425735453437934135918208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400128150075425735453437934135918208399999999 rfl
  have hInt41 : (4 : Int) * 400128150075425735453437934135918208400000000 < (601932360068131132210121562109064869263114521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205284479902690454816612949783521774189343562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601932360068131132210121562109064869263114521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G016082F02LogDown_exact : rdn (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK) = q11EdgeS000G016082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogArgument = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601932360068131132210121562109064869263114521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK) = N3.frac (601932360068131132210121562109064869263114521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800256300150851470906875868271836416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827024578131 : Int) * 800256300150851470906875868271836416800000000 ≤ (601932360068131132210121562109064869263114521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627354051372788272673957416000995619412535296 rfl
  have hInt18 : (601932360068131132210121562109064869263114521 : Int) * 1099511627776 < ((827024578131 : Int)+1) * 800256300150851470906875868271836416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172902248778063198232918452270840797387464703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK)) = N3.frac (827024578131) 1099511627776 := root129_rdn_cert (827024578131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F02LogDown = N3.frac (827024578131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827024578131 : Int) * 1099511627776 = (827024578131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK)) = q11EdgeS000G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F02LogUp_exact : rup (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK) = q11EdgeS000G016082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogArgument = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601932360068131132210121562109064869263114521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (601932360068131132210121562109064869263114521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK) = N3.frac (601932360068131132210121562109064869263114521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800256300150851470906875868271836416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827024578132 : Int)-1) * 800256300150851470906875868271836416800000000 < (601932360068131132210121562109064869263114521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627354051372788272673957416000995619412535295 rfl
  have hInt18 : (601932360068131132210121562109064869263114521 : Int) * 1099511627776 ≤ (827024578132 : Int) * 800256300150851470906875868271836416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172902248778063198232918452270840797387464704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK)) = N3.frac (827024578132) 1099511627776 := root129_rup_cert (827024578132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F02LogUp = N3.frac (206756144533) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827024578132 : Int) * 274877906944 = (206756144533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082F02LogArgument / pow2z q11EdgeS000G016082F02LogK)) = q11EdgeS000G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F02LogY_exact : logCoordinate q11EdgeS000G016082F02LogDown = q11EdgeS000G016082F02LogY := by
  have hBridge1 : q11EdgeS000G016082F02LogDown = N3.frac (827024578131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827024578131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272487049645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082F02LogDown - (1 : Rat)) = N3.frac (-272487049645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827024578131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926536205907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082F02LogDown + (1 : Rat)) = N3.frac (1926536205907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272487049645 : Int) * 1099511627776 * (1926536205907 : Int) = (-272487049645 : Int) * 1099511627776 * (1926536205907 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082F02LogDown - (1 : Rat)) / (q11EdgeS000G016082F02LogDown + (1 : Rat))) = N3.frac (-272487049645) (1926536205907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082F02LogDown = ((q11EdgeS000G016082F02LogDown - (1 : Rat)) / (q11EdgeS000G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082F02LogDown = N3.frac (-272487049645) (1926536205907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt23 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272487049645 : Int) * 1926536205907 = (-272487049645 : Int) * 1926536205907 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082F02LogDown = q11EdgeS000G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082F02LogH0 : Rat := ((491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332 : Rat) / 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557)
def q11EdgeS000G016082F02LogH1 : Rat := ((44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191 : Rat) / 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893)
def q11EdgeS000G016082F02LogH2 : Rat := ((35946354430215907091284168945719458249049927930588337645688682298875344936032 : Rat) / 177160252408132005242039985064837151733200504012226787821483477315540806830785)
def q11EdgeS000G016082F02LogH3 : Rat := ((1385345572612505957745750895652179822988483750469599 : Rat) / 9546450731998969135886085961557823210768078821580293)
def q11EdgeS000G016082F02LogH4 : Rat := ((41495202009394055970253364 : Rat) / 367442633514383331467572251)
def q11EdgeS000G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F02LogP1 : Rat := ((74249192224236694626025 : Rat) / 3711541752670538701692649)
def q11EdgeS000G016082F02LogP2 : Rat := ((5512942545951650835748292060405189114607300625 : Rat) / 13775542181816694279777901820429759322897660637201)
def q11EdgeS000G016082F02LogP3 : Rat := ((409331530815536959787816525445016726587819913326831715886169123765625 : Rat) / 51128499973486870199722939412651414641616307074235725201005332558597635449)
def q11EdgeS000G016082F02LogP4 : Rat := ((30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625 : Rat) / 189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401)
def q11EdgeS000G016082F02LogP5 : Rat := ((2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625 : Rat) / 704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249)
def q11EdgeS000G016082F02LogP6 : Rat := ((167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625 : Rat) / 2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601)
theorem q11EdgeS000G016082F02LogH6_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 6 0 = q11EdgeS000G016082F02LogH6 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082F02LogH5_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 5 1 = q11EdgeS000G016082F02LogH5 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711541752670538701692649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH6)) = q11EdgeS000G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 5 0 q11EdgeS000G016082F02LogH6 q11EdgeS000G016082F02LogH5 q11EdgeS000G016082F02LogH6_exact hBridge32
theorem q11EdgeS000G016082F02LogH4_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 4 2 = q11EdgeS000G016082F02LogH4 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH4 = N3.frac (41495202009394055970253364) (367442633514383331467572251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40826959279375925718619139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (1 : Int) * (40826959279375925718619139 : Int) = (74249192224236694626025 : Int) * 3711541752670538701692649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH5) = N3.frac (74249192224236694626025) (40826959279375925718619139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40826959279375925718619139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367442633514383331467572251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40826959279375925718619139 + (74249192224236694626025 : Int) * 9) * (367442633514383331467572251 : Int) = (41495202009394055970253364 : Int) * 9 * 40826959279375925718619139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH5)) = N3.frac (41495202009394055970253364) (367442633514383331467572251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367442633514383331467572251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367442633514383331467572251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41495202009394055970253364 : Int) * 367442633514383331467572251 = (41495202009394055970253364 : Int) * 367442633514383331467572251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH5)) = q11EdgeS000G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 4 1 q11EdgeS000G016082F02LogH5 q11EdgeS000G016082F02LogH4 q11EdgeS000G016082F02LogH5_exact hBridge32
theorem q11EdgeS000G016082F02LogH3_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 3 3 = q11EdgeS000G016082F02LogH3 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH3 = N3.frac (1385345572612505957745750895652179822988483750469599) (9546450731998969135886085961557823210768078821580293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH4 = N3.frac (41495202009394055970253364) (367442633514383331467572251) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367442633514383331467572251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363778675999852733698012280222546172966868403082899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (41495202009394055970253364 : Int) * (1363778675999852733698012280222546172966868403082899 : Int) = (3080985230379032006819802204233378574516478198100 : Int) * 3711541752670538701692649 * 367442633514383331467572251 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH4) = N3.frac (3080985230379032006819802204233378574516478198100) (1363778675999852733698012280222546172966868403082899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363778675999852733698012280222546172966868403082899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9546450731998969135886085961557823210768078821580293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363778675999852733698012280222546172966868403082899 + (3080985230379032006819802204233378574516478198100 : Int) * 7) * (9546450731998969135886085961557823210768078821580293 : Int) = (1385345572612505957745750895652179822988483750469599 : Int) * 7 * 1363778675999852733698012280222546172966868403082899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH4)) = N3.frac (1385345572612505957745750895652179822988483750469599) (9546450731998969135886085961557823210768078821580293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9546450731998969135886085961557823210768078821580293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9546450731998969135886085961557823210768078821580293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1385345572612505957745750895652179822988483750469599 : Int) * 9546450731998969135886085961557823210768078821580293 = (1385345572612505957745750895652179822988483750469599 : Int) * 9546450731998969135886085961557823210768078821580293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH4)) = q11EdgeS000G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 3 2 q11EdgeS000G016082F02LogH4 q11EdgeS000G016082F02LogH3 q11EdgeS000G016082F02LogH4_exact hBridge32
theorem q11EdgeS000G016082F02LogH2_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 2 4 = q11EdgeS000G016082F02LogH2 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH2 = N3.frac (35946354430215907091284168945719458249049927930588337645688682298875344936032) (177160252408132005242039985064837151733200504012226787821483477315540806830785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH3 = N3.frac (1385345572612505957745750895652179822988483750469599) (9546450731998969135886085961557823210768078821580293) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9546450731998969135886085961557823210768078821580293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35432050481626401048407997012967430346640100802445357564296695463108161366157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (1385345572612505957745750895652179822988483750469599 : Int) * (35432050481626401048407997012967430346640100802445357564296695463108161366157 : Int) = (102860789717901208575234386550405580481965425628596016278397367153436713975 : Int) * 3711541752670538701692649 * 9546450731998969135886085961557823210768078821580293 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH3) = N3.frac (102860789717901208575234386550405580481965425628596016278397367153436713975) (35432050481626401048407997012967430346640100802445357564296695463108161366157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35432050481626401048407997012967430346640100802445357564296695463108161366157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177160252408132005242039985064837151733200504012226787821483477315540806830785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35432050481626401048407997012967430346640100802445357564296695463108161366157 + (102860789717901208575234386550405580481965425628596016278397367153436713975 : Int) * 5) * (177160252408132005242039985064837151733200504012226787821483477315540806830785 : Int) = (35946354430215907091284168945719458249049927930588337645688682298875344936032 : Int) * 5 * 35432050481626401048407997012967430346640100802445357564296695463108161366157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH3)) = N3.frac (35946354430215907091284168945719458249049927930588337645688682298875344936032) (177160252408132005242039985064837151733200504012226787821483477315540806830785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177160252408132005242039985064837151733200504012226787821483477315540806830785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177160252408132005242039985064837151733200504012226787821483477315540806830785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35946354430215907091284168945719458249049927930588337645688682298875344936032 : Int) * 177160252408132005242039985064837151733200504012226787821483477315540806830785 = (35946354430215907091284168945719458249049927930588337645688682298875344936032 : Int) * 177160252408132005242039985064837151733200504012226787821483477315540806830785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH3)) = q11EdgeS000G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 2 3 q11EdgeS000G016082F02LogH3 q11EdgeS000G016082F02LogH2 q11EdgeS000G016082F02LogH3_exact hBridge32
theorem q11EdgeS000G016082F02LogH1_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 1 5 = q11EdgeS000G016082F02LogH1 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH1 = N3.frac (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191) (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH2 = N3.frac (35946354430215907091284168945719458249049927930588337645688682298875344936032) (177160252408132005242039985064837151733200504012226787821483477315540806830785) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177160252408132005242039985064837151733200504012226787821483477315540806830785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (35946354430215907091284168945719458249049927930588337645688682298875344936032 : Int) * (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) = (533797555969928637672421006229558625883292109997284897054087677121546883356010457772578994357486560 : Int) * 3711541752670538701692649 * 177160252408132005242039985064837151733200504012226787821483477315540806830785 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH2) = N3.frac (533797555969928637672421006229558625883292109997284897054087677121546883356010457772578994357486560) (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 + (533797555969928637672421006229558625883292109997284897054087677121546883356010457772578994357486560 : Int) * 3) * (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) = (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191 : Int) * 3 * 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH2)) = N3.frac (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191) (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191 : Int) * 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 = (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191 : Int) * 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH2)) = q11EdgeS000G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 1 4 q11EdgeS000G016082F02LogH2 q11EdgeS000G016082F02LogH1 q11EdgeS000G016082F02LogH2_exact hBridge32
theorem q11EdgeS000G016082F02LogH0_exact : hsum (q11EdgeS000G016082F02LogY ^ 2) 0 6 = q11EdgeS000G016082F02LogH0 := by
  have hBridge1 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt2 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge6 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge8 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F02LogH0 = N3.frac (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332) (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F02LogH1 = N3.frac (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191) (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893) := rfl
  have hInt19 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74249192224236694626025 : Int) * (44369642471065481132646094241120386840074084999578471186123053207892187292830259473723147329078913191 : Int) * (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) = (3294410112754797322640436894011745368308979579674731533102765147470607482421837330518062758424989024055010537749457184395775 : Int) * 3711541752670538701692649 * 131507534745286657484921019704672484642572378668743558867206896592311921228422747047851705004164279893 := rfl
  have hBridge23 : ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH1) = N3.frac (3294410112754797322640436894011745368308979579674731533102765147470607482421837330518062758424989024055010537749457184395775) (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 + (3294410112754797322640436894011745368308979579674731533102765147470607482421837330518062758424989024055010537749457184395775 : Int) * 1) * (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) = (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332 : Int) * 1 * 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH1)) = N3.frac (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332) (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332 : Int) * 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 = (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332 : Int) * 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F02LogY ^ 2) * q11EdgeS000G016082F02LogH1)) = q11EdgeS000G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 0 5 q11EdgeS000G016082F02LogH1 q11EdgeS000G016082F02LogH0 q11EdgeS000G016082F02LogH1_exact hBridge32
theorem q11EdgeS000G016082F02LogP0_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F02LogP0 := by
  have hBridge1 : q11EdgeS000G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082F02LogP1_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F02LogP1 := by
  have hBridge1 : q11EdgeS000G016082F02LogP1 = N3.frac (74249192224236694626025) (3711541752670538701692649) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74249192224236694626025 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP0 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74249192224236694626025 : Int) * 3711541752670538701692649 = (74249192224236694626025 : Int) * 3711541752670538701692649 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP0 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 0 q11EdgeS000G016082F02LogP0 q11EdgeS000G016082F02LogP1 q11EdgeS000G016082F02LogP0_exact hBridge19
theorem q11EdgeS000G016082F02LogP2_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F02LogP2 := by
  have hBridge1 : q11EdgeS000G016082F02LogP2 = N3.frac (5512942545951650835748292060405189114607300625) (13775542181816694279777901820429759322897660637201) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP1 = N3.frac (74249192224236694626025) (3711541752670538701692649) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13775542181816694279777901820429759322897660637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74249192224236694626025 : Int) * (74249192224236694626025 : Int) * (13775542181816694279777901820429759322897660637201 : Int) = (5512942545951650835748292060405189114607300625 : Int) * 3711541752670538701692649 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP1 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (5512942545951650835748292060405189114607300625) (13775542181816694279777901820429759322897660637201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13775542181816694279777901820429759322897660637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13775542181816694279777901820429759322897660637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5512942545951650835748292060405189114607300625 : Int) * 13775542181816694279777901820429759322897660637201 = (5512942545951650835748292060405189114607300625 : Int) * 13775542181816694279777901820429759322897660637201 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP1 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 1 q11EdgeS000G016082F02LogP1 q11EdgeS000G016082F02LogP2 q11EdgeS000G016082F02LogP1_exact hBridge19
theorem q11EdgeS000G016082F02LogP3_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F02LogP3 := by
  have hBridge1 : q11EdgeS000G016082F02LogP3 = N3.frac (409331530815536959787816525445016726587819913326831715886169123765625) (51128499973486870199722939412651414641616307074235725201005332558597635449) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP2 = N3.frac (5512942545951650835748292060405189114607300625) (13775542181816694279777901820429759322897660637201) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (13775542181816694279777901820429759322897660637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51128499973486870199722939412651414641616307074235725201005332558597635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5512942545951650835748292060405189114607300625 : Int) * (74249192224236694626025 : Int) * (51128499973486870199722939412651414641616307074235725201005332558597635449 : Int) = (409331530815536959787816525445016726587819913326831715886169123765625 : Int) * 13775542181816694279777901820429759322897660637201 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP2 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (409331530815536959787816525445016726587819913326831715886169123765625) (51128499973486870199722939412651414641616307074235725201005332558597635449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51128499973486870199722939412651414641616307074235725201005332558597635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51128499973486870199722939412651414641616307074235725201005332558597635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409331530815536959787816525445016726587819913326831715886169123765625 : Int) * 51128499973486870199722939412651414641616307074235725201005332558597635449 = (409331530815536959787816525445016726587819913326831715886169123765625 : Int) * 51128499973486870199722939412651414641616307074235725201005332558597635449 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP2 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 2 q11EdgeS000G016082F02LogP2 q11EdgeS000G016082F02LogP3 q11EdgeS000G016082F02LogP2_exact hBridge19
theorem q11EdgeS000G016082F02LogP4_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F02LogP4 := by
  have hBridge1 : q11EdgeS000G016082F02LogP4 = N3.frac (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625) (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP3 = N3.frac (409331530815536959787816525445016726587819913326831715886169123765625) (51128499973486870199722939412651414641616307074235725201005332558597635449) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (51128499973486870199722939412651414641616307074235725201005332558597635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409331530815536959787816525445016726587819913326831715886169123765625 : Int) * (74249192224236694626025 : Int) * (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 : Int) = (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625 : Int) * 51128499973486870199722939412651414641616307074235725201005332558597635449 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP3 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625) (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625 : Int) * 189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 = (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625 : Int) * 189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP3 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 3 q11EdgeS000G016082F02LogP3 q11EdgeS000G016082F02LogP4 q11EdgeS000G016082F02LogP3_exact hBridge19
theorem q11EdgeS000G016082F02LogP5_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F02LogP5 := by
  have hBridge1 : q11EdgeS000G016082F02LogP5 = N3.frac (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625) (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP4 = N3.frac (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625) (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30392535514963869786668771734967376771155815492498521118436868120037323200719606549125390625 : Int) * (74249192224236694626025 : Int) * (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 : Int) = (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625 : Int) * 189765562403011049761790793224635619974851917270914226359605911388617490950104974095024105345114401 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP4 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625) (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625 : Int) * 704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 = (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625 : Int) * 704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP4 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 4 q11EdgeS000G016082F02LogP4 q11EdgeS000G016082F02LogP5 q11EdgeS000G016082F02LogP4_exact hBridge19
theorem q11EdgeS000G016082F02LogP6_exact : (q11EdgeS000G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F02LogP6 := by
  have hBridge1 : q11EdgeS000G016082F02LogP6 = N3.frac (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625) (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601) := rfl
  have hBridge2 : q11EdgeS000G016082F02LogP5 = N3.frac (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625) (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249) := rfl
  have hBridge3 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hInt4 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge8 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge10 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge9.trans hBridge8
  have hInt11 : (704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2256621211632492946032941409118113101706934796818423922313543330102182695616889480815696810877742875124816416015625 : Int) * (74249192224236694626025 : Int) * (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 : Int) = (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625 : Int) * 704322808077782115547926578171234577052129481920765541158615802456237689886996113621537544067253842891715070686121245738249 * 3711541752670538701692649 := rfl
  have hBridge15 : (q11EdgeS000G016082F02LogP5 * (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625) (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625 : Int) * 2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 = (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625 : Int) * 2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 := rfl
  have hBridge19 : (q11EdgeS000G016082F02LogP5 * (q11EdgeS000G016082F02LogY ^ 2)) = q11EdgeS000G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02LogY ^ 2) 5 q11EdgeS000G016082F02LogP5 q11EdgeS000G016082F02LogP6 q11EdgeS000G016082F02LogP5_exact hBridge19
def q11EdgeS000G016082F02LogPositive : QI := ⟨((3497490337589 : Rat) / 1099511627776), ((109296573051 : Rat) / 34359738368)⟩
theorem q11EdgeS000G016082F02LogPositive_exact : logPos q11EdgeS000G016082F02LogArgument q11EdgeS000G016082F02LogK = q11EdgeS000G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082F02LogArgument q11EdgeS000G016082F02LogK q11EdgeS000G016082F02LogDown q11EdgeS000G016082F02LogUp q11EdgeS000G016082F02LogY q11EdgeS000G016082F02LogH0 q11EdgeS000G016082F02LogP6 q11EdgeS000G016082F02LogPositive
    q11EdgeS000G016082F02LogDown_exact q11EdgeS000G016082F02LogUp_exact q11EdgeS000G016082F02LogY_exact q11EdgeS000G016082F02LogH0_exact q11EdgeS000G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02LogDown = N3.frac (827024578131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082F02LogUp = N3.frac (206756144533) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G016082F02LogY = N3.frac (-272487049645) (1926536205907) := rfl
  have hBridge7 : q11EdgeS000G016082F02LogH0 = N3.frac (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332) (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557) := rfl
  have hBridge8 : q11EdgeS000G016082F02LogP6 = N3.frac (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625) (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827024578131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827024578130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926536205907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926536205906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272487049645 : Int) * 1 < (0 : Int) * 1926536205907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272487049644 rfl
  have hBridge16 : q11EdgeS000G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082F02LogY) = N3.frac (272487049645) (1926536205907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272487049645) (1926536205907))
  have hInt18 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272487049645 : Int) * (491390116110657803397353555566677307265434710550765251556023516249643326574110144070243580797031902148013554523231480481002332 : Int) * (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) = (-133897442963707127187941327957314465532531427166352576393487093371104025341742498598966564967883400589254551569504690727653730919044772140 : Int) * 1926536205907 * 488095705997903006074713118672665561897125730971090520022920751102172719091688306739725518038606913123958543985482023296606557 := rfl
  have hBridge22 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0) = N3.frac (-133897442963707127187941327957314465532531427166352576393487093371104025341742498598966564967883400589254551569504690727653730919044772140) (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133897442963707127187941327957314465532531427166352576393487093371104025341742498598966564967883400589254551569504690727653730919044772140 : Int) * (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) = (-267794885927414254375882655914628931065062854332705152786974186742208050683484997197933129935766801178509103139009381455307461838089544280 : Int) * 1 * 940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) = N3.frac (-267794885927414254375882655914628931065062854332705152786974186742208050683484997197933129935766801178509103139009381455307461838089544280) (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5036203587839261404361669936165677412731829491100869217225670295183587170678846325133786608528925108633858413071207160303553108765211851251722221229666212667107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272487049645 : Int) * (167552302119790883708091360219339923582973012548467717153460317725431966320136078580223498889700732666989414567278669509285599179931640625 : Int) * (5036203587839261404361669936165677412731829491100869217225670295183587170678846325133786608528925108633858413071207160303553108765211851251722221229666212667107 : Int) = (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 1926536205907 * 2614123509538846886716014667325835233637510037965597232464610549760306945306666544447650311723524695400479906549678304676861697713746465213901431601 := rfl
  have hBridge32 : ((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) = N3.frac (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125) (5036203587839261404361669936165677412731829491100869217225670295183587170678846325133786608528925108633858413071207160303553108765211851251722221229666212667107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926536205907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272487049645 : Int) * (-272487049645 : Int) * (3711541752670538701692649 : Int) = (74249192224236694626025 : Int) * 1926536205907 * 1926536205907 := rfl
  have hBridge37 : (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) = N3.frac (74249192224236694626025) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082F02LogY ^ 2) = (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogY) := pow_two q11EdgeS000G016082F02LogY
  have hBridge39 : (q11EdgeS000G016082F02LogY ^ 2) = N3.frac (74249192224236694626025) (3711541752670538701692649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711541752670538701692649 - (74249192224236694626025 : Int) * 1) * (3711541752670538701692649 : Int) = (3637292560446302007066624 : Int) * 1 * 3711541752670538701692649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2)) = N3.frac (3637292560446302007066624) (3711541752670538701692649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5036203587839261404361669936165677412731829491100869217225670295183587170678846325133786608528925108633858413071207160303553108765211851251722221229666212667107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711541752670538701692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4935454607175144186999953929966632782105107863035412098502222206185416530657524247828816949081822509093663113283798206433817178059891937857645447551494266028032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637292560446302007066624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 3711541752670538701692649 * (4935454607175144186999953929966632782105107863035412098502222206185416530657524247828816949081822509093663113283798206433817178059891937857645447551494266028032 : Int) = (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 5036203587839261404361669936165677412731829491100869217225670295183587170678846325133786608528925108633858413071207160303553108765211851251722221229666212667107 * (3637292560446302007066624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))) = N3.frac (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125) (4935454607175144186999953929966632782105107863035412098502222206185416530657524247828816949081822509093663113283798206433817178059891937857645447551494266028032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4935454607175144186999953929966632782105107863035412098502222206185416530657524247828816949081822509093663113283798206433817178059891937857645447551494266028032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * (2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 : Int) = (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 1 * 4935454607175144186999953929966632782105107863035412098502222206185416530657524247828816949081822509093663113283798206433817178059891937857645447551494266028032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2)))) = N3.frac (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125) (2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G016082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206756144533 : Int) * 1099511627776 - (827024578131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827024578131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827024578131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827024578131 : Int) = (1 : Int) * 1099511627776 * (827024578131 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) / q11EdgeS000G016082F02LogDown) = N3.frac (1) (827024578131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-267794885927414254375882655914628931065062854332705152786974186742208050683484997197933129935766801178509103139009381455307461838089544280 : Int) * 2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 - (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199) * (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) = (-162341391062104824391432572588394696765431025477032930035827611181830261456428406939535896714847140832307454254277099975302879968075612087852153546882253613981995 : Int) * 940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 * 2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) = N3.frac (-162341391062104824391432572588394696765431025477032930035827611181830261456428406939535896714847140832307454254277099975302879968075612087852153546882253613981995) (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-162341391062104824391432572588394696765431025477032930035827611181830261456428406939535896714847140832307454254277099975302879968075612087852153546882253613981995 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) * (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Int) = (172928243289533411417297907388823062384174374306052217269052985553915742715593882592442604455688707844509374161229437670953611159742244508488710677907358926208904816468452537541 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogK : Rat) * L2.lo)) = N3.frac (172928243289533411417297907388823062384174374306052217269052985553915742715593882592442604455688707844509374161229437670953611159742244508488710677907358926208904816468452537541) (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-267794885927414254375882655914628931065062854332705152786974186742208050683484997197933129935766801178509103139009381455307461838089544280 : Int) * 2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 + (45655832465849497265985112160282855846484073546989530812674759679587253685744887607244981657153485921422817859883549011126252852225604246690673828125 : Int) * 940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199) * (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) = (-162341391041011829792210104851509574947380346075957288057118447946374522484459095736721758640299959306702543758579758124036680324935283270123924384911162305388245 : Int) * 940334049552698600621367784621116547487588870793588733147213358504918518743102893725388016476687850757612258110546511652398180830918332199 * 2467727303587572093499976964983316391052553931517706049251111103092708265328762123914408474540911254546831556641899103216908589029945968928822723775747133014016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) = N3.frac (-162341391041011829792210104851509574947380346075957288057118447946374522484459095736721758640299959306702543758579758124036680324935283270123924384911162305388245) (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827024578131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-162341391041011829792210104851509574947380346075957288057118447946374522484459095736721758640299959306702543758579758124036680324935283270123924384911162305388245 : Int) * 827024578131 + (1 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) * (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) = (-162341391040322557644558847862801096668769458852923496028795967617782931652960352527224774754797921096880219113817394651544561622815358686590921574467801236348629 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 * 827024578131 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) / q11EdgeS000G016082F02LogDown)) = N3.frac (-162341391040322557644558847862801096668769458852923496028795967617782931652960352527224774754797921096880219113817394651544561622815358686590921574467801236348629) (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-162341391040322557644558847862801096668769458852923496028795967617782931652960352527224774754797921096880219113817394651544561622815358686590921574467801236348629 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696) * (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Int) = (172928243291610730252530065073267227219594414438447500437721479144742757666379813963786522302988659396761988843289150826963276533847855057030424525329390326102298928670237428539 : Int) * 570045007128729153598494678911146086333139958180590097377006664814415609290944050624228357618950499800318089584278692843105884065917518822558049192197587726237696 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) / q11EdgeS000G016082F02LogDown)) + ((q11EdgeS000G016082F02LogK : Rat) * L2.hi)) = N3.frac (172928243291610730252530065073267227219594414438447500437721479144742757666379813963786522302988659396761988843289150826963276533847855057030424525329390326102298928670237428539) (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497490337589 : Int) * 54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 ≤ (172928243289533411417297907388823062384174374306052217269052985553915742715593882592442604455688707844509374161229437670953611159742244508488710677907358926208904816468452537541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28100733521441747292765256371017345949657202203259425662281142074101966482322493476429933889088563805704757857619779607848049219320083089781996494802572367074781303502658338816 rfl
  have hInt115 : (172928243289533411417297907388823062384174374306052217269052985553915742715593882592442604455688707844509374161229437670953611159742244508488710677907358926208904816468452537541 : Int) * 1099511627776 < ((3497490337589 : Int)+1) * 54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26262994727986921072569700647944187247091527329038671698044353151271836588789571898347703365526313876057755263439513456565582607645012317947920000730187082525218696497341661183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogK : Rat) * L2.lo))) = N3.frac (3497490337589) 1099511627776 := root129_rdn_cert (3497490337589 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497490337632 : Int)-1) * 54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 < (172928243291610730252530065073267227219594414438447500437721479144742757666379813963786522302988659396761988843289150826963276533847855057030424525329390326102298928670237428539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28860360981291710432607693552180418347394908493889887104644853182130170122190780737756706938473989795271123368958883174399366848202131380922949423796428660353670177316367499263 rfl
  have hInt119 : (172928243291610730252530065073267227219594414438447500437721479144742757666379813963786522302988659396761988843289150826963276533847855057030424525329390326102298928670237428539 : Int) * 1099511627776 ≤ (3497490337632 : Int) * 54363728249428668365334957018961533196748729532298097360325495225373803071112065374777637254614877681762513121059293064413631826965095407729916495532759449600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25503367268136957932727263466781114849353821038408210255680642043243632948921284637020930316140887886491389752100409890014264978762964026806967071736330789246329822683632500736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) / q11EdgeS000G016082F02LogDown)) + ((q11EdgeS000G016082F02LogK : Rat) * L2.hi))) = N3.frac (3497490337632) 1099511627776 := root129_rup_cert (3497490337632 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082F02LogPositive.lo = N3.frac (3497490337589) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082F02LogPositive.hi = N3.frac (109296573051) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497490337589 : Int) * 1099511627776 = (3497490337589 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogK : Rat) * L2.lo))) = q11EdgeS000G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497490337632 : Int) * 34359738368 = (109296573051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082F02LogY * q11EdgeS000G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F02LogY) * q11EdgeS000G016082F02LogP6) / ((1 : Rat) - (q11EdgeS000G016082F02LogY ^ 2))))) + ((q11EdgeS000G016082F02LogUp - q11EdgeS000G016082F02LogDown) / q11EdgeS000G016082F02LogDown)) + ((q11EdgeS000G016082F02LogK : Rat) * L2.hi))) = q11EdgeS000G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082F02LogValue : QI := ⟨((3497490337589 : Rat) / 1099511627776), ((109296573051 : Rat) / 34359738368)⟩
theorem q11EdgeS000G016082F02LogValue_exact : logI q11EdgeS000G016082F02LogArgument = q11EdgeS000G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082F02LogArgument q11EdgeS000G016082F02LogK q11EdgeS000G016082F02LogPositive q11EdgeS000G016082F02LogValue q11EdgeS000G016082F02LogK_exact q11EdgeS000G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02LogArgument = N3.frac (601932360068131132210121562109064869263114521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (601932360068131132210121562109064869263114521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601932360068131132210121562109064869263114520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F02LogPositive.lo = N3.frac (3497490337589) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082F02LogPositive.hi = N3.frac (109296573051) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G016082F02LogValue.lo = N3.frac (3497490337589) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082F02LogValue.hi = N3.frac (109296573051) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497490337589 : Int) * 1099511627776 = (3497490337589 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082F02LogPositive.lo = q11EdgeS000G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109296573051 : Int) * 34359738368 = (109296573051 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G016082F02LogPositive.hi = q11EdgeS000G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082F02AtanMagnitude : Rat := ((24533881893329309091461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082F02AtanReduced : Rat := ((144911394650000000000 : Rat) / 24533881893329309091461)
def q11EdgeS000G016082F02AtanRatio : Rat := ((144911394650000000000 : Rat) / 24533881893329309091461)
def q11EdgeS000G016082F02AtanDown : Rat := ((6494356013 : Rat) / 1099511627776)
def q11EdgeS000G016082F02AtanUp : Rat := ((3247178007 : Rat) / 549755813888)
def q11EdgeS000G016082F02AtanIndex : Nat := 0
theorem q11EdgeS000G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082F02AtanArgument = q11EdgeS000G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082F02AtanArgument = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (24533881893329309091461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533881893329309091461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082F02AtanMagnitude = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533881893329309091461 : Int) * 144911394650000000000 = (24533881893329309091461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082F02AtanArgument = q11EdgeS000G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082F02AtanMagnitude = q11EdgeS000G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G016082F02AtanMagnitude = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (24533881893329309091461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24388970498679309091460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (24533881893329309091461 : Int) = (144911394650000000000 : Int) * 1 * (24533881893329309091461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082F02AtanMagnitude) = N3.frac (144911394650000000000) (24533881893329309091461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082F02AtanReduced = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hInt14 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 24533881893329309091461 = (144911394650000000000 : Int) * 24533881893329309091461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082F02AtanMagnitude) = q11EdgeS000G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082F02AtanIndex_exact : atIdx q11EdgeS000G016082F02AtanReduced = q11EdgeS000G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G016082F02AtanReduced = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24533881893329309091461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24533881893329309091460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 24533881893329309091461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23374590736129309091460 rfl
  have hBridge13 : q11EdgeS000G016082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082F02AtanIndex]
theorem q11EdgeS000G016082F02AtanRatio_exact : (q11EdgeS000G016082F02AtanReduced - (q11EdgeS000G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082F02AtanReduced * ((q11EdgeS000G016082F02AtanIndex : Rat) / 4)) = q11EdgeS000G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G016082F02AtanReduced = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 24533881893329309091461) * (24533881893329309091461 : Int) = (144911394650000000000 : Int) * 24533881893329309091461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082F02AtanReduced - ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (24533881893329309091461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24533881893329309091461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082F02AtanReduced * ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082F02AtanReduced * ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (24533881893329309091461 : Int) = (144911394650000000000 : Int) * 24533881893329309091461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F02AtanReduced - ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F02AtanReduced * ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (24533881893329309091461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082F02AtanRatio = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hInt35 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24533881893329309091461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 24533881893329309091461 = (144911394650000000000 : Int) * 24533881893329309091461 := rfl
  have hBridge38 : ((q11EdgeS000G016082F02AtanReduced - ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F02AtanReduced * ((q11EdgeS000G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082F02AtanDown_exact : rdn q11EdgeS000G016082F02AtanRatio = q11EdgeS000G016082F02AtanDown := by
  have hBridge1 : q11EdgeS000G016082F02AtanRatio = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hInt2 : 0 < (24533881893329309091461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6494356013 : Int) * 24533881893329309091461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18736814711134687695007 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((6494356013 : Int)+1) * 24533881893329309091461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5797067182194621396453 rfl
  have hBridge5 : (rdn q11EdgeS000G016082F02AtanRatio) = N3.frac (6494356013) 1099511627776 := root129_rdn_cert (6494356013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6494356013 : Int) * 1099511627776 = (6494356013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082F02AtanRatio) = q11EdgeS000G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082F02AtanUp_exact : rup q11EdgeS000G016082F02AtanRatio = q11EdgeS000G016082F02AtanUp := by
  have hBridge1 : q11EdgeS000G016082F02AtanRatio = N3.frac (144911394650000000000) (24533881893329309091461) := rfl
  have hInt2 : 0 < (24533881893329309091461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6494356014 : Int)-1) * 24533881893329309091461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18736814711134687695006 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (6494356014 : Int) * 24533881893329309091461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5797067182194621396454 rfl
  have hBridge5 : (rup q11EdgeS000G016082F02AtanRatio) = N3.frac (6494356014) 1099511627776 := root129_rup_cert (6494356014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F02AtanUp = N3.frac (3247178007) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6494356014 : Int) * 549755813888 = (3247178007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082F02AtanRatio) = q11EdgeS000G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082F02AtanH0 : Rat := ((8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082F02AtanH1 : Rat := ((2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082F02AtanH2 : Rat := ((1224394504296795526691293835700196200563322790907917274646565674543009546013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082F02AtanH3 : Rat := ((144684736096925092758220677099334719534004988037679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082F02AtanH4 : Rat := ((13297804425820708618462415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F02AtanP1 : Rat := ((42176660023589256169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082F02AtanP2 : Rat := ((1778870650745432074742084086606704556561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082F02AtanP3 : Rat := ((75026822662431070641441196229901707926428001997616978674809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082F02AtanP4 : Rat := ((3164380792083476979210268381047737693849207260699940064051300395443879648146721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082F02AtanP5 : Rat := ((133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082F02AtanP6 : Rat := ((5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082F02AtanH6_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 6 0 = q11EdgeS000G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082F02AtanH5_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 5 1 = q11EdgeS000G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-42176660023589256169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH6)) = q11EdgeS000G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 5 0 q11EdgeS000G016082F02AtanH6 q11EdgeS000G016082F02AtanH5 q11EdgeS000G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6fb90342f1b3f16 : q11EdgeS000G016082F02AtanH4 = N3.frac (13297804425820708618462415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanH4_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 4 2 = q11EdgeS000G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH4 = N3.frac (13297804425820708618462415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6fb90342f1b3f16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42176660023589256169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-42176660023589256169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH5) = N3.frac (-42176660023589256169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-42176660023589256169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297804425820708618462415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH5)) = N3.frac (13297804425820708618462415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297804425820708618462415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297804425820708618462415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH5)) = q11EdgeS000G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 4 1 q11EdgeS000G016082F02AtanH5 q11EdgeS000G016082F02AtanH4 q11EdgeS000G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6064a2b36ea760e9 : q11EdgeS000G016082F02AtanH3 = N3.frac (144684736096925092758220677099334719534004988037679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanH3_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 3 3 = q11EdgeS000G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH3 = N3.frac (144684736096925092758220677099334719534004988037679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6064a2b36ea760e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH4 = N3.frac (13297804425820708618462415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6fb90342f1b3f16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-42176660023589256169 : Int) * (13297804425820708618462415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-560856976328020563445905653899915990333388135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH4) = N3.frac (-560856976328020563445905653899915990333388135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-560856976328020563445905653899915990333388135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684736096925092758220677099334719534004988037679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH4)) = N3.frac (144684736096925092758220677099334719534004988037679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684736096925092758220677099334719534004988037679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684736096925092758220677099334719534004988037679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH4)) = q11EdgeS000G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 3 2 q11EdgeS000G016082F02AtanH4 q11EdgeS000G016082F02AtanH3 q11EdgeS000G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88d0cc2482ff226f : q11EdgeS000G016082F02AtanH2 = N3.frac (1224394504296795526691293835700196200563322790907917274646565674543009546013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanH2_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 2 4 = q11EdgeS000G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH2 = N3.frac (1224394504296795526691293835700196200563322790907917274646565674543009546013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88d0cc2482ff226f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH3 = N3.frac (144684736096925092758220677099334719534004988037679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6064a2b36ea760e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42176660023589256169 : Int) * (144684736096925092758220677099334719534004988037679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6102318924962741986266462929266181024709925377332666341484590555191751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH3) = N3.frac (-6102318924962741986266462929266181024709925377332666341484590555191751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6102318924962741986266462929266181024709925377332666341484590555191751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224394504296795526691293835700196200563322790907917274646565674543009546013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH3)) = N3.frac (1224394504296795526691293835700196200563322790907917274646565674543009546013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224394504296795526691293835700196200563322790907917274646565674543009546013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224394504296795526691293835700196200563322790907917274646565674543009546013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH3)) = q11EdgeS000G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 2 3 q11EdgeS000G016082F02AtanH3 q11EdgeS000G016082F02AtanH2 q11EdgeS000G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_038a1d5c5fc99aae : q11EdgeS000G016082F02AtanH1 = N3.frac (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanH1_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 1 5 = q11EdgeS000G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH1 = N3.frac (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_038a1d5c5fc99aae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH2 = N3.frac (1224394504296795526691293835700196200563322790907917274646565674543009546013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88d0cc2482ff226f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42176660023589256169 : Int) * (1224394504296795526691293835700196200563322790907917274646565674543009546013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-51640870742477039632552505953357244356833599481023041621457705304769335631821990769113049604197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH2) = N3.frac (-51640870742477039632552505953357244356833599481023041621457705304769335631821990769113049604197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-51640870742477039632552505953357244356833599481023041621457705304769335631821990769113049604197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH2)) = N3.frac (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH2)) = q11EdgeS000G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 1 4 q11EdgeS000G016082F02AtanH2 q11EdgeS000G016082F02AtanH1 q11EdgeS000G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3fc6495df3bd516 : q11EdgeS000G016082F02AtanH0 = N3.frac (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanH0_exact : hsum (-q11EdgeS000G016082F02AtanDown ^ 2) 0 6 = q11EdgeS000G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge8 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (-42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F02AtanH0 = N3.frac (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3fc6495df3bd516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F02AtanH1 = N3.frac (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_038a1d5c5fc99aae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42176660023589256169 : Int) * (2467013385617908668126617518119879335121766889722452926247211599329359013941008013285752097362141083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-104050384838850434532322011938270375920869653594638149405899034961259741387453593416052329334209282952227355169206091027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH1) = N3.frac (-104050384838850434532322011938270375920869653594638149405899034961259741387453593416052329334209282952227355169206091027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-104050384838850434532322011938270375920869653594638149405899034961259741387453593416052329334209282952227355169206091027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH1)) = N3.frac (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F02AtanDown ^ 2)) * q11EdgeS000G016082F02AtanH1)) = q11EdgeS000G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F02AtanDown ^ 2) 0 5 q11EdgeS000G016082F02AtanH1 q11EdgeS000G016082F02AtanH0 q11EdgeS000G016082F02AtanH1_exact hBridge33
theorem q11EdgeS000G016082F02AtanP0_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd3f6573d4622adc : q11EdgeS000G016082F02AtanP1 = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP1_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP1 = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd3f6573d4622adc
  have hBridge2 : q11EdgeS000G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP0 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42176660023589256169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (42176660023589256169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP0 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 0 q11EdgeS000G016082F02AtanP0 q11EdgeS000G016082F02AtanP1 q11EdgeS000G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df187e9f764a666b : q11EdgeS000G016082F02AtanP2 = N3.frac (1778870650745432074742084086606704556561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP2_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP2 = N3.frac (1778870650745432074742084086606704556561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df187e9f764a666b
  have hBridge2 : q11EdgeS000G016082F02AtanP1 = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd3f6573d4622adc
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42176660023589256169 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1778870650745432074742084086606704556561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP1 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (1778870650745432074742084086606704556561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1778870650745432074742084086606704556561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1778870650745432074742084086606704556561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP1 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 1 q11EdgeS000G016082F02AtanP1 q11EdgeS000G016082F02AtanP2 q11EdgeS000G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21fd31f3eee855fb : q11EdgeS000G016082F02AtanP3 = N3.frac (75026822662431070641441196229901707926428001997616978674809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP3_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP3 = N3.frac (75026822662431070641441196229901707926428001997616978674809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21fd31f3eee855fb
  have hBridge2 : q11EdgeS000G016082F02AtanP2 = N3.frac (1778870650745432074742084086606704556561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df187e9f764a666b
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1778870650745432074742084086606704556561 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (75026822662431070641441196229901707926428001997616978674809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP2 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (75026822662431070641441196229901707926428001997616978674809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75026822662431070641441196229901707926428001997616978674809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (75026822662431070641441196229901707926428001997616978674809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP2 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 2 q11EdgeS000G016082F02AtanP2 q11EdgeS000G016082F02AtanP3 q11EdgeS000G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4eb22857938f317 : q11EdgeS000G016082F02AtanP4 = N3.frac (3164380792083476979210268381047737693849207260699940064051300395443879648146721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP4_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP4 = N3.frac (3164380792083476979210268381047737693849207260699940064051300395443879648146721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4eb22857938f317
  have hBridge2 : q11EdgeS000G016082F02AtanP3 = N3.frac (75026822662431070641441196229901707926428001997616978674809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21fd31f3eee855fb
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75026822662431070641441196229901707926428001997616978674809 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3164380792083476979210268381047737693849207260699940064051300395443879648146721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP3 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (3164380792083476979210268381047737693849207260699940064051300395443879648146721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3164380792083476979210268381047737693849207260699940064051300395443879648146721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3164380792083476979210268381047737693849207260699940064051300395443879648146721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP3 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 3 q11EdgeS000G016082F02AtanP3 q11EdgeS000G016082F02AtanP4 q11EdgeS000G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_df0dfe46addd7f5f : q11EdgeS000G016082F02AtanP5 = N3.frac (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP5_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP5 = N3.frac (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df0dfe46addd7f5f
  have hBridge2 : q11EdgeS000G016082F02AtanP4 = N3.frac (3164380792083476979210268381047737693849207260699940064051300395443879648146721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4eb22857938f317
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3164380792083476979210268381047737693849207260699940064051300395443879648146721 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP4 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP4 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 4 q11EdgeS000G016082F02AtanP4 q11EdgeS000G016082F02AtanP5 q11EdgeS000G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49d30d72bff84901 : q11EdgeS000G016082F02AtanP6 = N3.frac (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanP6_exact : (q11EdgeS000G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G016082F02AtanP6 = N3.frac (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49d30d72bff84901
  have hBridge2 : q11EdgeS000G016082F02AtanP5 = N3.frac (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df0dfe46addd7f5f
  have hBridge3 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6494356013 : Int) * (6494356013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42176660023589256169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F02AtanDown ^ 2) = (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanDown) := pow_two q11EdgeS000G016082F02AtanDown
  have hBridge10 : (q11EdgeS000G016082F02AtanDown ^ 2) = N3.frac (42176660023589256169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133463012852880889290698823711006184638438094982198979832095571750354453986500559215198587766371849 : Int) * (42176660023589256169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F02AtanP5 * (q11EdgeS000G016082F02AtanDown ^ 2)) = N3.frac (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F02AtanP5 * (q11EdgeS000G016082F02AtanDown ^ 2)) = q11EdgeS000G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F02AtanDown ^ 2) 5 q11EdgeS000G016082F02AtanP5 q11EdgeS000G016082F02AtanP6 q11EdgeS000G016082F02AtanP5_exact hBridge19
def q11EdgeS000G016082F02AtanSeries : QI := ⟨((913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Rat) / (45045 * 2 ^ 520)), ((913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082F02AtanShifted : QI := ⟨((913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Rat) / (45045 * 2 ^ 520)), ((913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082F02AtanPositive : QI := ⟨((4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082F02AtanValue : QI := ⟨((1720614545687 : Rat) / 1099511627776), ((1720614545689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c41419d9e2f85b37 : q11EdgeS000G016082F02AtanSeries.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86545e9d43b4ae1b : q11EdgeS000G016082F02AtanSeries.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanSeries_exact : atser q11EdgeS000G016082F02AtanRatio = q11EdgeS000G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082F02AtanRatio q11EdgeS000G016082F02AtanDown q11EdgeS000G016082F02AtanUp q11EdgeS000G016082F02AtanH0 q11EdgeS000G016082F02AtanP6 q11EdgeS000G016082F02AtanSeries
    q11EdgeS000G016082F02AtanDown_exact q11EdgeS000G016082F02AtanUp_exact q11EdgeS000G016082F02AtanH0_exact q11EdgeS000G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02AtanDown = N3.frac (6494356013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082F02AtanUp = N3.frac (3247178007) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082F02AtanH0 = N3.frac (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3fc6495df3bd516
  have hBridge7 : q11EdgeS000G016082F02AtanP6 = N3.frac (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49d30d72bff84901
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6494356013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6494356013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6494356013 : Int) * (8947391777186299412723227608978497874176509702499664833808828771378382750546967285798305096786343376642452263530400858456813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (58107547588836599812237461927137120456865933209781539443931012823888602314230176031438512210522936084380633608724119423419365407366569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) = N3.frac (58107547588836599812237461927137120456865933209781539443931012823888602314230176031438512210522936084380633608724119423419365407366569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6494356013 : Int) * (5629024118819880487384592257181869368938522577291341291308597247410071735383909607466982627891497993872315069771186481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) = N3.frac (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat)) = N3.frac (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((58107547588836599812237461927137120456865933209781539443931012823888602314230176031438512210522936084380633608724119423419365407366569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) - ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat))) = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((58107547588836599812237461927137120456865933209781539443931012823888602314230176031438512210522936084380633608724119423419365407366569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (36556886633379917307187497368982315770746409527168279568045173172312848051451838222701668328413691508082106527599019457026660253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (913220289730194624150841782967920347268510745479252407698674475764575255741823548840766984814396225063465995613702596440151473894579713378740006291351880768517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) + ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat))) = N3.frac (913220289730194624150841782967920347268510745479252407698674475764575255741823548840766984814396225063465995613702596440151473894579713378740006291351880768517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3247178007 : Int) * 1099511627776 - (6494356013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082F02AtanUp - q11EdgeS000G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((913220289730194624150841782967920347268510745479252407698674475764575255741823548840766984814396225063465995613702596440151473894579713378740006291351880768517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) + ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F02AtanUp - q11EdgeS000G016082F02AtanDown)) = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082F02AtanSeries.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41419d9e2f85b37
  have hBridge52 : q11EdgeS000G016082F02AtanSeries.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86545e9d43b4ae1b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) - ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat))) = q11EdgeS000G016082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanH0) + ((q11EdgeS000G016082F02AtanDown * q11EdgeS000G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F02AtanUp - q11EdgeS000G016082F02AtanDown)) = q11EdgeS000G016082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7707343e83554cc2 : q11EdgeS000G016082F02AtanShifted.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41ca707d07ba8457 : q11EdgeS000G016082F02AtanShifted.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanShifted_exact : atanS q11EdgeS000G016082F02AtanReduced = q11EdgeS000G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082F02AtanReduced q11EdgeS000G016082F02AtanRatio q11EdgeS000G016082F02AtanIndex q11EdgeS000G016082F02AtanSeries q11EdgeS000G016082F02AtanShifted
    q11EdgeS000G016082F02AtanIndex_exact q11EdgeS000G016082F02AtanRatio_exact q11EdgeS000G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02AtanSeries.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41419d9e2f85b37
  have hBridge5 : q11EdgeS000G016082F02AtanSeries.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86545e9d43b4ae1b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082F02AtanSeries.lo) = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082F02AtanSeries.hi) = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082F02AtanShifted.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7707343e83554cc2
  have hBridge17 : q11EdgeS000G016082F02AtanShifted.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ca707d07ba8457
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082F02AtanSeries.lo) = q11EdgeS000G016082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082F02AtanSeries.hi) = q11EdgeS000G016082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e401cb289c76fee8 : q11EdgeS000G016082F02AtanPositive.lo = N3.frac (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37d9852f59529ecb : q11EdgeS000G016082F02AtanPositive.hi = N3.frac (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F02AtanPositive_exact : atanP q11EdgeS000G016082F02AtanMagnitude = q11EdgeS000G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082F02AtanMagnitude q11EdgeS000G016082F02AtanReduced q11EdgeS000G016082F02AtanShifted q11EdgeS000G016082F02AtanPositive
    q11EdgeS000G016082F02AtanReduced_exact q11EdgeS000G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02AtanMagnitude = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (24533881893329309091461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24388970498679309091460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082F02AtanShifted.lo = N3.frac (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7707343e83554cc2
  have hBridge24 : q11EdgeS000G016082F02AtanShifted.hi = N3.frac (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ca707d07ba8457
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (913220289870813787599825653030504394484543921721698011035018101255025980988148418815903327172715413475960991454597000552515235222905167443213547102973721746437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F02AtanShifted.hi) = N3.frac (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (913220289730194624150841782714581122899187918540443050931627027473302637718547371434213934730268188066904756730380034924244591743570715142478801454157125215227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F02AtanShifted.lo) = N3.frac (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082F02AtanPositive.lo = N3.frac (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e401cb289c76fee8
  have hBridge46 : q11EdgeS000G016082F02AtanPositive.hi = N3.frac (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37d9852f59529ecb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F02AtanShifted.hi) = q11EdgeS000G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F02AtanShifted.lo) = q11EdgeS000G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082F02AtanValue_exact : atanI q11EdgeS000G016082F02AtanArgument = q11EdgeS000G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082F02AtanArgument q11EdgeS000G016082F02AtanMagnitude q11EdgeS000G016082F02AtanPositive q11EdgeS000G016082F02AtanValue
    q11EdgeS000G016082F02AtanMagnitude_exact q11EdgeS000G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02AtanArgument = N3.frac (24533881893329309091461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (24533881893329309091461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533881893329309091461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F02AtanPositive.lo = N3.frac (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e401cb289c76fee8
  have hBridge10 : q11EdgeS000G016082F02AtanPositive.hi = N3.frac (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37d9852f59529ecb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720614545687 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1924114128504130548304612090869070187350281863970729637408066785709949490016771945135569283212812977130299511459840229722160499194577280599371110930425984960112748749737951232 rfl
  have hInt13 : (4614856300978682069794340703321368715844112882638800434352920042199623795884621215477777720927826984047870166845715543035325810681841568933349206942739633845435169828997561807 : Int) * 1099511627776 < ((1720614545687 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1024883470149503662390270507002913888881690955309467431437430407807857447164199361358768742963594078046934302270678638250043327227610870002372559574842853439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082F02AtanPositive.lo) = N3.frac (1720614545687) 1099511627776 := root129_rdn_cert (1720614545687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720614545689 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1924114144716416303633383186610867805251265292220841075710243099079329091485865271743635783128631946040657369567366720448644623552287170624276929270669371065878453218101428223 rfl
  have hInt17 : (4614856300981364167500602259886031297442657104648798915221891778278250644557202603258524588568948195435098331180169221484968972919884545130142575196875427284967516416387187249 : Int) * 1099511627776 ≤ (1720614545689 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1024883453937217907061499411261116270980707527059355993135254094438477845695106034750702243047775109136576444163152147523559202869900979977466741234599467334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082F02AtanPositive.hi) = N3.frac (1720614545689) 1099511627776 := root129_rup_cert (1720614545689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082F02AtanValue.lo = N3.frac (1720614545687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082F02AtanValue.hi = N3.frac (1720614545689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720614545687 : Int) * 1099511627776 = (1720614545687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082F02AtanPositive.lo) = q11EdgeS000G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720614545689 : Int) * 1099511627776 = (1720614545689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082F02AtanPositive.hi) = q11EdgeS000G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082F02 : EV := ⟨⟨((1617496484879 : Rat) / 549755813888), ((404374121233 : Rat) / 137438953472)⟩, ⟨((3497490337589 : Rat) / 2199023255552), ((109296573051 : Rat) / 68719476736)⟩, ⟨((1720614545687 : Rat) / 1099511627776), ((1720614545689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082F02AtU_exact : edge q11EdgeS000G016082F02U q11EdgeS000G016082Y = q11EdgeS000G016082F02 := by
  refine q11Edge082_exact q11EdgeS000G016082F02U q11EdgeS000G016082Y q11EdgeS000G016082F02LogArgument q11EdgeS000G016082F02AtanArgument q11EdgeS000G016082F02LogValue q11EdgeS000G016082F02AtanValue q11EdgeS000G016082F02
    q11EdgeS000G016082F02LogArgument_exact q11EdgeS000G016082F02AtanArgument_exact q11EdgeS000G016082F02LogValue_exact q11EdgeS000G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F02U = N3.frac (24533881893329309091461) (5000800873831521445000) := rfl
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
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (24533881893329309091461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533881893329309091461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082F02LogValue.lo = N3.frac (3497490337589) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082F02LogValue.hi = N3.frac (109296573051) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497490337589 : Int) * (2199023255552 : Int) = (3497490337589 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) = N3.frac (3497490337589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (109296573051 : Int) * (68719476736 : Int) = (109296573051 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) = N3.frac (109296573051) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082F02AtanValue.lo = N3.frac (1720614545687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082F02AtanValue.hi = N3.frac (1720614545689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497490337589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298467082037 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298467082037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24533881893329309091461 : Int) * (1298467082037 : Int) * (10996877417940278691941203312640000 : Int) = (31856438033071696871118620223186057 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (31856438033071696871118620223186057) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1720614545687 : Int) * (8591310482765842728079065088 : Int) = (389588521047780175585234375 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.lo) = N3.frac (389588521047780175585234375) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31856438033071696871118620223186057 : Int) * 8591310482765842728079065088 + (389588521047780175585234375 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (32355111340012855495867720223186057 : Int) * 10996877417940278691941203312640000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.lo)) = N3.frac (32355111340012855495867720223186057) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((109296573051 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40577096315 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (40577096315) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24533881893329309091461 : Int) * (40577096315 : Int) * (68730483862126741824632520704000 : Int) = (199102737713291586203323628213243 : Int) * 5000800873831521445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (199102737713291586203323628213243) (68730483862126741824632520704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1720614545689 : Int) * (8591310482765842728079065088 : Int) = (389588521048233023693515625 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.hi) = N3.frac (389588521048233023693515625) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((199102737713291586203323628213243 : Int) * 8591310482765842728079065088 + (389588521048233023693515625 : Int) * 68730483862126741824632520704000) * (68730483862126741824632520704000 : Int) = (202219445881677450392871753213243 : Int) * 68730483862126741824632520704000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.hi)) = N3.frac (202219445881677450392871753213243) (68730483862126741824632520704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3234992969758 : Int) * 10996877417940278691941203312640000 ≤ (32355111340012855495867720223186057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3942233898343777888114609835999232 rfl
  have hInt80 : (32355111340012855495867720223186057 : Int) * 1099511627776 < ((3234992969758 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7054643519596500803826593476640767 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.lo))) = N3.frac (3234992969758) 1099511627776 := root129_rdn_cert (3234992969758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68730483862126741824632520704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3234992969864 : Int)-1) * 68730483862126741824632520704000 < (202219445881677450392871753213243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61530212280098401858973826285567 rfl
  have hInt84 : (202219445881677450392871753213243 : Int) * 1099511627776 ≤ (3234992969864 : Int) * 68730483862126741824632520704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7200271582028339965658694418432 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.hi))) = N3.frac (3234992969864) 1099511627776 := root129_rup_cert (3234992969864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082F02.g.lo = N3.frac (1617496484879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3234992969758 : Int) * 549755813888 = (1617496484879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.lo))) = q11EdgeS000G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082F02.g.hi = N3.frac (404374121233) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3234992969864 : Int) * 137438953472 = (404374121233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F02AtanValue.hi))) = q11EdgeS000G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082F02.l.lo = N3.frac (3497490337589) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497490337589 : Int) * 2199023255552 = (3497490337589 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.lo) = q11EdgeS000G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082F02.l.hi = N3.frac (109296573051) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (109296573051 : Int) * 68719476736 = (109296573051 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F02LogValue.hi) = q11EdgeS000G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082F02.a.lo = N3.frac (1720614545687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720614545687 : Int) * 1099511627776 = (1720614545687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082F02AtanValue.lo = q11EdgeS000G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082F02.a.hi = N3.frac (1720614545689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720614545689 : Int) * 1099511627776 = (1720614545689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082F02AtanValue.hi = q11EdgeS000G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082F02_exact : edge (q11EdgeS000G016082X + frequencyEdge 2) q11EdgeS000G016082Y = q11EdgeS000G016082F02 := by
  rw [q11EdgeS000G016082F02U_exact]
  exact q11EdgeS000G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
