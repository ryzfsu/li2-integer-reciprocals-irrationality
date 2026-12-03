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
def q11EdgeS000G016082P04U : Rat := ((8281279053376864395211 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082P04LogArgument : Rat := ((68600582072197823301529262402743752799734521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082P04AtanArgument : Rat := ((8281279053376864395211 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082P04U_exact : q11EdgeS000G016082X - pinnedEdge 4 = q11EdgeS000G016082P04U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (24 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (8281279053376864395211 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 4) = N3.frac (8281279053376864395211) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P04U = N3.frac (8281279053376864395211) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281279053376864395211 : Int) * 5000800873831521445000 = (8281279053376864395211 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 4) = q11EdgeS000G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P04LogArgument_exact : q11EdgeS000G016082P04U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P04LogArgument := by
  have hBridge1 : q11EdgeS000G016082P04U = N3.frac (8281279053376864395211) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281279053376864395211 : Int) * (8281279053376864395211 : Int) * (25008009379714108465839870883494888025000000 : Int) = (68579582759898415252906762402743752799734521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082P04U * q11EdgeS000G016082P04U) = N3.frac (68579582759898415252906762402743752799734521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04U ^ 2) = (q11EdgeS000G016082P04U * q11EdgeS000G016082P04U) := pow_two q11EdgeS000G016082P04U
  have hBridge8 : (q11EdgeS000G016082P04U ^ 2) = N3.frac (68579582759898415252906762402743752799734521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68579582759898415252906762402743752799734521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P04U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P04LogArgument = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 = (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P04U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P04AtanArgument_exact : q11EdgeS000G016082P04U / q11EdgeS000G016082Y = q11EdgeS000G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P04U = N3.frac (8281279053376864395211) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281279053376864395211 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (8281279053376864395211 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P04U / q11EdgeS000G016082Y) = N3.frac (8281279053376864395211) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P04AtanArgument = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281279053376864395211 : Int) * 144911394650000000000 = (8281279053376864395211 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P04U / q11EdgeS000G016082Y) = q11EdgeS000G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P04LogK : Int := 2
def q11EdgeS000G016082P04LogDown : Rat := ((754029804165 : Rat) / 1099511627776)
def q11EdgeS000G016082P04LogUp : Rat := ((377014902083 : Rat) / 549755813888)
def q11EdgeS000G016082P04LogY : Rat := ((-345481823611 : Rat) / 1853541431941)
theorem q11EdgeS000G016082P04LogK_exact : logRed q11EdgeS000G016082P04LogArgument = q11EdgeS000G016082P04LogK := by
  have hBridge1 : q11EdgeS000G016082P04LogArgument = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7040768222984716250036645537685936756552119 : Int) * 68600582072197823301529262402743752799734521 + (19313844256791746152669913978050051853305220 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P04LogArgument.num = (68600582072197823301529262402743752799734521 : Int) ∧ q11EdgeS000G016082P04LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-7040768222984716250036645537685936756552119) (19313844256791746152669913978050051853305220) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68600582072197823301529262402743752799734521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68600582072197823301529262402743752799734521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68600582072197823301529262402743752799734521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68600582072197823301529262402743752799734521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P04LogArgument / pow2z (1 : Int)) = N3.frac (68600582072197823301529262402743752799734521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50016018759428216931679741766989776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50016018759428216931679741766989776049999999 rfl
  have hInt41 : (4 : Int) * 50016018759428216931679741766989776050000000 < (68600582072197823301529262402743752799734521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737671178880602177868820140272154199203562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68600582072197823301529262402743752799734521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G016082P04LogDown_exact : rdn (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK) = q11EdgeS000G016082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogArgument = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68600582072197823301529262402743752799734521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK) = N3.frac (68600582072197823301529262402743752799734521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754029804165 : Int) * 100032037518856433863359483533979552100000000 ≤ (68600582072197823301529262402743752799734521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14062531409236036415276736373646028869655296 rfl
  have hInt18 : (68600582072197823301529262402743752799734521 : Int) * 1099511627776 < ((754029804165 : Int)+1) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85969506109620397448082747160333523230344703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK)) = N3.frac (754029804165) 1099511627776 := root129_rdn_cert (754029804165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P04LogDown = N3.frac (754029804165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754029804165 : Int) * 1099511627776 = (754029804165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK)) = q11EdgeS000G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P04LogUp_exact : rup (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK) = q11EdgeS000G016082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogArgument = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68600582072197823301529262402743752799734521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (68600582072197823301529262402743752799734521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK) = N3.frac (68600582072197823301529262402743752799734521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754029804166 : Int)-1) * 100032037518856433863359483533979552100000000 < (68600582072197823301529262402743752799734521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14062531409236036415276736373646028869655295 rfl
  have hInt18 : (68600582072197823301529262402743752799734521 : Int) * 1099511627776 ≤ (754029804166 : Int) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85969506109620397448082747160333523230344704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK)) = N3.frac (754029804166) 1099511627776 := root129_rup_cert (754029804166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P04LogUp = N3.frac (377014902083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754029804166 : Int) * 549755813888 = (377014902083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P04LogArgument / pow2z q11EdgeS000G016082P04LogK)) = q11EdgeS000G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P04LogY_exact : logCoordinate q11EdgeS000G016082P04LogDown = q11EdgeS000G016082P04LogY := by
  have hBridge1 : q11EdgeS000G016082P04LogDown = N3.frac (754029804165) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754029804165 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345481823611 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P04LogDown - (1 : Rat)) = N3.frac (-345481823611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754029804165 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853541431941 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P04LogDown + (1 : Rat)) = N3.frac (1853541431941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345481823611 : Int) * 1099511627776 * (1853541431941 : Int) = (-345481823611 : Int) * 1099511627776 * (1853541431941 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P04LogDown - (1 : Rat)) / (q11EdgeS000G016082P04LogDown + (1 : Rat))) = N3.frac (-345481823611) (1853541431941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P04LogDown = ((q11EdgeS000G016082P04LogDown - (1 : Rat)) / (q11EdgeS000G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P04LogDown = N3.frac (-345481823611) (1853541431941) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt23 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345481823611 : Int) * 1853541431941 = (-345481823611 : Int) * 1853541431941 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P04LogDown = q11EdgeS000G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P04LogH0 : Rat := ((1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748 : Rat) / 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465)
def q11EdgeS000G016082P04LogH1 : Rat := ((164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923 : Rat) / 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265)
def q11EdgeS000G016082P04LogH2 : Rat := ((28819385565427496366385574697142776425773536258259059801721441053576726528608 : Rat) / 140513168859188125664175483234231266572986103358123235405098007196434216346065)
def q11EdgeS000G016082P04LogH3 : Rat := ((1201014850260787613158315684253853515662013432227199 : Rat) / 8179795146268893253136720286809220134396764867315173)
def q11EdgeS000G016082P04LogH4 : Rat := ((38865993453151059139016180 : Rat) / 340125968152267380767720619)
def q11EdgeS000G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P04LogP1 : Rat := ((119357690445582117079321 : Rat) / 3435615839921892735027481)
def q11EdgeS000G016082P04LogP2 : Rat := ((14246258268503404598338025717869727211405821041 : Rat) / 11803456199522212486488773862639567293501825205361)
def q11EdgeS000G016082P04LogP3 : Rat := ((1700400484419844049731533483596473097997148771045012207707844927793161 : Rat) / 40552141084902777969459013920413063946027735456889822627733912610803525641)
def q11EdgeS000G016082P04LogP4 : Rat := ((202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681 : Rat) / 139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321)
def q11EdgeS000G016082P04LogP5 : Rat := ((24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601 : Rat) / 478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401)
def q11EdgeS000G016082P04LogP6 : Rat := ((2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921 : Rat) / 1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881)
theorem q11EdgeS000G016082P04LogH6_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 6 0 = q11EdgeS000G016082P04LogH6 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P04LogH5_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 5 1 = q11EdgeS000G016082P04LogH5 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435615839921892735027481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH6)) = q11EdgeS000G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 5 0 q11EdgeS000G016082P04LogH6 q11EdgeS000G016082P04LogH5 q11EdgeS000G016082P04LogH6_exact hBridge32
theorem q11EdgeS000G016082P04LogH4_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 4 2 = q11EdgeS000G016082P04LogH4 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH4 = N3.frac (38865993453151059139016180) (340125968152267380767720619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37791774239140820085302291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (1 : Int) * (37791774239140820085302291 : Int) = (119357690445582117079321 : Int) * 3435615839921892735027481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH5) = N3.frac (119357690445582117079321) (37791774239140820085302291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37791774239140820085302291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340125968152267380767720619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37791774239140820085302291 + (119357690445582117079321 : Int) * 9) * (340125968152267380767720619 : Int) = (38865993453151059139016180 : Int) * 9 * 37791774239140820085302291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH5)) = N3.frac (38865993453151059139016180) (340125968152267380767720619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340125968152267380767720619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340125968152267380767720619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38865993453151059139016180 : Int) * 340125968152267380767720619 = (38865993453151059139016180 : Int) * 340125968152267380767720619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH5)) = q11EdgeS000G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 4 1 q11EdgeS000G016082P04LogH5 q11EdgeS000G016082P04LogH4 q11EdgeS000G016082P04LogH5_exact hBridge32
theorem q11EdgeS000G016082P04LogH3_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 3 3 = q11EdgeS000G016082P04LogH3 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH3 = N3.frac (1201014850260787613158315684253853515662013432227199) (8179795146268893253136720286809220134396764867315173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH4 = N3.frac (38865993453151059139016180) (340125968152267380767720619) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340125968152267380767720619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168542163752699036162388612401317162056680695330739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (38865993453151059139016180 : Int) * (1168542163752699036162388612401317162056680695330739 : Int) = (4638955215441225285132438836076621943618962413780 : Int) * 3435615839921892735027481 * 340125968152267380767720619 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH4) = N3.frac (4638955215441225285132438836076621943618962413780) (1168542163752699036162388612401317162056680695330739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168542163752699036162388612401317162056680695330739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8179795146268893253136720286809220134396764867315173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168542163752699036162388612401317162056680695330739 + (4638955215441225285132438836076621943618962413780 : Int) * 7) * (8179795146268893253136720286809220134396764867315173 : Int) = (1201014850260787613158315684253853515662013432227199 : Int) * 7 * 1168542163752699036162388612401317162056680695330739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH4)) = N3.frac (1201014850260787613158315684253853515662013432227199) (8179795146268893253136720286809220134396764867315173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8179795146268893253136720286809220134396764867315173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8179795146268893253136720286809220134396764867315173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201014850260787613158315684253853515662013432227199 : Int) * 8179795146268893253136720286809220134396764867315173 = (1201014850260787613158315684253853515662013432227199 : Int) * 8179795146268893253136720286809220134396764867315173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH4)) = q11EdgeS000G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 3 2 q11EdgeS000G016082P04LogH4 q11EdgeS000G016082P04LogH3 q11EdgeS000G016082P04LogH4_exact hBridge32
theorem q11EdgeS000G016082P04LogH2_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 2 4 = q11EdgeS000G016082P04LogH2 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH2 = N3.frac (28819385565427496366385574697142776425773536258259059801721441053576726528608) (140513168859188125664175483234231266572986103358123235405098007196434216346065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH3 = N3.frac (1201014850260787613158315684253853515662013432227199) (8179795146268893253136720286809220134396764867315173) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8179795146268893253136720286809220134396764867315173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28102633771837625132835096646846253314597220671624647081019601439286843269213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (1201014850260787613158315684253853515662013432227199 : Int) * (28102633771837625132835096646846253314597220671624647081019601439286843269213 : Int) = (143350358717974246710095610059304622235263117326882544140367922857976651879 : Int) * 3435615839921892735027481 * 8179795146268893253136720286809220134396764867315173 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH3) = N3.frac (143350358717974246710095610059304622235263117326882544140367922857976651879) (28102633771837625132835096646846253314597220671624647081019601439286843269213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28102633771837625132835096646846253314597220671624647081019601439286843269213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140513168859188125664175483234231266572986103358123235405098007196434216346065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28102633771837625132835096646846253314597220671624647081019601439286843269213 + (143350358717974246710095610059304622235263117326882544140367922857976651879 : Int) * 5) * (140513168859188125664175483234231266572986103358123235405098007196434216346065 : Int) = (28819385565427496366385574697142776425773536258259059801721441053576726528608 : Int) * 5 * 28102633771837625132835096646846253314597220671624647081019601439286843269213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH3)) = N3.frac (28819385565427496366385574697142776425773536258259059801721441053576726528608) (140513168859188125664175483234231266572986103358123235405098007196434216346065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140513168859188125664175483234231266572986103358123235405098007196434216346065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140513168859188125664175483234231266572986103358123235405098007196434216346065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28819385565427496366385574697142776425773536258259059801721441053576726528608 : Int) * 140513168859188125664175483234231266572986103358123235405098007196434216346065 = (28819385565427496366385574697142776425773536258259059801721441053576726528608 : Int) * 140513168859188125664175483234231266572986103358123235405098007196434216346065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH3)) = q11EdgeS000G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 2 3 q11EdgeS000G016082P04LogH3 q11EdgeS000G016082P04LogH2 q11EdgeS000G016082P04LogH3_exact hBridge32
theorem q11EdgeS000G016082P04LogH1_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 1 5 = q11EdgeS000G016082P04LogH1 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH1 = N3.frac (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923) (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH2 = N3.frac (28819385565427496366385574697142776425773536258259059801721441053576726528608) (140513168859188125664175483234231266572986103358123235405098007196434216346065) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140513168859188125664175483234231266572986103358123235405098007196434216346065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (28819385565427496366385574697142776425773536258259059801721441053576726528608 : Int) * (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) = (3439815301150172661943584168552577845459368092522972616905442498048091147692144449877973228111715168 : Int) * 3435615839921892735027481 * 140513168859188125664175483234231266572986103358123235405098007196434216346065 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH2) = N3.frac (3439815301150172661943584168552577845459368092522972616905442498048091147692144449877973228111715168) (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 + (3439815301150172661943584168552577845459368092522972616905442498048091147692144449877973228111715168 : Int) * 3) * (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) = (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923 : Int) * 3 * 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH2)) = N3.frac (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923) (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923 : Int) * 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 = (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923 : Int) * 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH2)) = q11EdgeS000G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 1 4 q11EdgeS000G016082P04LogH2 q11EdgeS000G016082P04LogH1 q11EdgeS000G016082P04LogH2_exact hBridge32
theorem q11EdgeS000G016082P04LogH0_exact : hsum (q11EdgeS000G016082P04LogY ^ 2) 0 6 = q11EdgeS000G016082P04LogH0 := by
  have hBridge1 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt2 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge6 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge8 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P04LogH0 = N3.frac (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748) (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P04LogH1 = N3.frac (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923) (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265) := rfl
  have hInt19 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119357690445582117079321 : Int) * (164356238184565624248456550340717132201229908306624113366967255808862956957569324321263232573838785923 : Int) * (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) = (19617181000033747129175648661128443407309050108359382060094549073075963078399815987895234636105567579175163789269605329198283 : Int) * 3435615839921892735027481 * 482749268650246354759538898516493663067311620642303422250185439932444597429631539614155778037181212265 := rfl
  have hBridge23 : ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH1) = N3.frac (19617181000033747129175648661128443407309050108359382060094549073075963078399815987895234636105567579175163789269605329198283) (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 + (19617181000033747129175648661128443407309050108359382060094549073075963078399815987895234636105567579175163789269605329198283 : Int) * 1) * (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) = (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748 : Int) * 1 * 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH1)) = N3.frac (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748) (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748 : Int) * 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 = (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748 : Int) * 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P04LogY ^ 2) * q11EdgeS000G016082P04LogH1)) = q11EdgeS000G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 0 5 q11EdgeS000G016082P04LogH1 q11EdgeS000G016082P04LogH0 q11EdgeS000G016082P04LogH1_exact hBridge32
theorem q11EdgeS000G016082P04LogP0_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P04LogP0 := by
  have hBridge1 : q11EdgeS000G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P04LogP1_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P04LogP1 := by
  have hBridge1 : q11EdgeS000G016082P04LogP1 = N3.frac (119357690445582117079321) (3435615839921892735027481) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119357690445582117079321 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP0 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119357690445582117079321 : Int) * 3435615839921892735027481 = (119357690445582117079321 : Int) * 3435615839921892735027481 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP0 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 0 q11EdgeS000G016082P04LogP0 q11EdgeS000G016082P04LogP1 q11EdgeS000G016082P04LogP0_exact hBridge19
theorem q11EdgeS000G016082P04LogP2_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P04LogP2 := by
  have hBridge1 : q11EdgeS000G016082P04LogP2 = N3.frac (14246258268503404598338025717869727211405821041) (11803456199522212486488773862639567293501825205361) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP1 = N3.frac (119357690445582117079321) (3435615839921892735027481) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11803456199522212486488773862639567293501825205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119357690445582117079321 : Int) * (119357690445582117079321 : Int) * (11803456199522212486488773862639567293501825205361 : Int) = (14246258268503404598338025717869727211405821041 : Int) * 3435615839921892735027481 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP1 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (14246258268503404598338025717869727211405821041) (11803456199522212486488773862639567293501825205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11803456199522212486488773862639567293501825205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11803456199522212486488773862639567293501825205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14246258268503404598338025717869727211405821041 : Int) * 11803456199522212486488773862639567293501825205361 = (14246258268503404598338025717869727211405821041 : Int) * 11803456199522212486488773862639567293501825205361 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP1 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 1 q11EdgeS000G016082P04LogP1 q11EdgeS000G016082P04LogP2 q11EdgeS000G016082P04LogP1_exact hBridge19
theorem q11EdgeS000G016082P04LogP3_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P04LogP3 := by
  have hBridge1 : q11EdgeS000G016082P04LogP3 = N3.frac (1700400484419844049731533483596473097997148771045012207707844927793161) (40552141084902777969459013920413063946027735456889822627733912610803525641) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP2 = N3.frac (14246258268503404598338025717869727211405821041) (11803456199522212486488773862639567293501825205361) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (11803456199522212486488773862639567293501825205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40552141084902777969459013920413063946027735456889822627733912610803525641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14246258268503404598338025717869727211405821041 : Int) * (119357690445582117079321 : Int) * (40552141084902777969459013920413063946027735456889822627733912610803525641 : Int) = (1700400484419844049731533483596473097997148771045012207707844927793161 : Int) * 11803456199522212486488773862639567293501825205361 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP2 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (1700400484419844049731533483596473097997148771045012207707844927793161) (40552141084902777969459013920413063946027735456889822627733912610803525641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40552141084902777969459013920413063946027735456889822627733912610803525641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40552141084902777969459013920413063946027735456889822627733912610803525641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1700400484419844049731533483596473097997148771045012207707844927793161 : Int) * 40552141084902777969459013920413063946027735456889822627733912610803525641 = (1700400484419844049731533483596473097997148771045012207707844927793161 : Int) * 40552141084902777969459013920413063946027735456889822627733912610803525641 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP2 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 2 q11EdgeS000G016082P04LogP2 q11EdgeS000G016082P04LogP3 q11EdgeS000G016082P04LogP2_exact hBridge19
theorem q11EdgeS000G016082P04LogP4_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P04LogP4 := by
  have hBridge1 : q11EdgeS000G016082P04LogP4 = N3.frac (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681) (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP3 = N3.frac (1700400484419844049731533483596473097997148771045012207707844927793161) (40552141084902777969459013920413063946027735456889822627733912610803525641) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (40552141084902777969459013920413063946027735456889822627733912610803525641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1700400484419844049731533483596473097997148771045012207707844927793161 : Int) * (119357690445582117079321 : Int) * (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 : Int) = (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681 : Int) * 40552141084902777969459013920413063946027735456889822627733912610803525641 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP3 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681) (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681 : Int) * 139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 = (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681 : Int) * 139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP3 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 3 q11EdgeS000G016082P04LogP3 q11EdgeS000G016082P04LogP4 q11EdgeS000G016082P04LogP3_exact hBridge19
theorem q11EdgeS000G016082P04LogP5_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P04LogP5 := by
  have hBridge1 : q11EdgeS000G016082P04LogP5 = N3.frac (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601) (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP4 = N3.frac (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681) (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202955874652901623666698052073624342270139528089745395106225244928975168519472784019318323681 : Int) * (119357690445582117079321 : Int) * (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 : Int) = (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601 : Int) * 139321578254039352022954949066809137970364104081472849134252652217155727973919636252281609823140321 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP4 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601) (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601 : Int) * 478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 = (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601 : Int) * 478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP4 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 4 q11EdgeS000G016082P04LogP4 q11EdgeS000G016082P04LogP5 q11EdgeS000G016082P04LogP4_exact hBridge19
theorem q11EdgeS000G016082P04LogP6_exact : (q11EdgeS000G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P04LogP6 := by
  have hBridge1 : q11EdgeS000G016082P04LogP6 = N3.frac (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921) (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881) := rfl
  have hBridge2 : q11EdgeS000G016082P04LogP5 = N3.frac (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601) (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401) := rfl
  have hBridge3 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hInt4 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge8 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge10 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge9.trans hBridge8
  have hInt11 : (478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24224344460933397899631618022494941554741140530475436312835806504446669181362154400764428658581185153867561429700601 : Int) * (119357690445582117079321 : Int) * (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 : Int) = (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921 : Int) * 478655421092495114364322273923436719810848427461148961712153093045900201657309586339829737292071204341050966735017654161401 * 3435615839921892735027481 := rfl
  have hBridge15 : (q11EdgeS000G016082P04LogP5 * (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921) (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921 : Int) * 1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 = (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921 : Int) * 1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 := rfl
  have hBridge19 : (q11EdgeS000G016082P04LogP5 * (q11EdgeS000G016082P04LogY ^ 2)) = q11EdgeS000G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04LogY ^ 2) 5 q11EdgeS000G016082P04LogP5 q11EdgeS000G016082P04LogP6 q11EdgeS000G016082P04LogP5_exact hBridge19
def q11EdgeS000G016082P04LogPositive : QI := ⟨((554761269291 : Rat) / 549755813888), ((554761270039 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082P04LogPositive_exact : logPos q11EdgeS000G016082P04LogArgument q11EdgeS000G016082P04LogK = q11EdgeS000G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P04LogArgument q11EdgeS000G016082P04LogK q11EdgeS000G016082P04LogDown q11EdgeS000G016082P04LogUp q11EdgeS000G016082P04LogY q11EdgeS000G016082P04LogH0 q11EdgeS000G016082P04LogP6 q11EdgeS000G016082P04LogPositive
    q11EdgeS000G016082P04LogDown_exact q11EdgeS000G016082P04LogUp_exact q11EdgeS000G016082P04LogY_exact q11EdgeS000G016082P04LogH0_exact q11EdgeS000G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04LogDown = N3.frac (754029804165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P04LogUp = N3.frac (377014902083) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P04LogY = N3.frac (-345481823611) (1853541431941) := rfl
  have hBridge7 : q11EdgeS000G016082P04LogH0 = N3.frac (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748) (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465) := rfl
  have hBridge8 : q11EdgeS000G016082P04LogP6 = N3.frac (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921) (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754029804165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754029804164 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853541431941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853541431940 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345481823611 : Int) * 1 < (0 : Int) * 1853541431941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345481823610 rfl
  have hBridge16 : q11EdgeS000G016082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P04LogY) = N3.frac (345481823611) (1853541431941) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345481823611) (1853541431941))
  have hInt18 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345481823611 : Int) * (1678158215085529318401552327805836677551898851261240534392705016477120161820977532655405274353132290620916763526105776998452748 : Int) * (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) = (-579773160455529439258574157783602517690259402229549427184103893507703276363486736496448717439787912153643954963639074442707553304454233028 : Int) * 1853541431941 * 1658541034085495571272376679144708234144589801152881152332610467404044198742577716667510039717026723041741599736836171669254465 := rfl
  have hBridge22 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0) = N3.frac (-579773160455529439258574157783602517690259402229549427184103893507703276363486736496448717439787912153643954963639074442707553304454233028) (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-579773160455529439258574157783602517690259402229549427184103893507703276363486736496448717439787912153643954963639074442707553304454233028 : Int) * (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) = (-1159546320911058878517148315567205035380518804459098854368207787015406552726973472992897434879575824307287909927278148885415106608908466056 : Int) * 1 * 3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) = N3.frac (-1159546320911058878517148315567205035380518804459098854368207787015406552726973472992897434879575824307287909927278148885415106608908466056) (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3048104671505915829595367626601446470729814370931019232189181998159450966445274316858244661242192599244996730755351352776821110274527245715736572238367798400021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345481823611 : Int) * (2891361807415240306912308237234272194054240334598072723669569150447624181105743577867796386566356926637036641038758074035159309917598371921 : Int) * (3048104671505915829595367626601446470729814370931019232189181998159450966445274316858244661242192599244996730755351352776821110274527245715736572238367798400021 : Int) = (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 1853541431941 * 1644476146569859854226872959374361573662898140049307633956407373451622419130752961548560132738137599438644136616327525845769405115422119475744460881 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) = N3.frac (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731) (3048104671505915829595367626601446470729814370931019232189181998159450966445274316858244661242192599244996730755351352776821110274527245715736572238367798400021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853541431941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345481823611 : Int) * (-345481823611 : Int) * (3435615839921892735027481 : Int) = (119357690445582117079321 : Int) * 1853541431941 * 1853541431941 := rfl
  have hBridge37 : (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) = N3.frac (119357690445582117079321) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P04LogY ^ 2) = (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogY) := pow_two q11EdgeS000G016082P04LogY
  have hBridge39 : (q11EdgeS000G016082P04LogY ^ 2) = N3.frac (119357690445582117079321) (3435615839921892735027481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435615839921892735027481 - (119357690445582117079321 : Int) * 1) * (3435615839921892735027481 : Int) = (3316258149476310617948160 : Int) * 1 * 3435615839921892735027481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2)) = N3.frac (3316258149476310617948160) (3435615839921892735027481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3048104671505915829595367626601446470729814370931019232189181998159450966445274316858244661242192599244996730755351352776821110274527245715736572238367798400021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435615839921892735027481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2942209614905057032585887616208165837391597880718117452179760944600764162367586612512298926188979202799302849037493919246339851338296882274074290770737165762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316258149476310617948160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 3435615839921892735027481 * (2942209614905057032585887616208165837391597880718117452179760944600764162367586612512298926188979202799302849037493919246339851338296882274074290770737165762560 : Int) = (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 3048104671505915829595367626601446470729814370931019232189181998159450966445274316858244661242192599244996730755351352776821110274527245715736572238367798400021 * (3316258149476310617948160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))) = N3.frac (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731) (2942209614905057032585887616208165837391597880718117452179760944600764162367586612512298926188979202799302849037493919246339851338296882274074290770737165762560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2942209614905057032585887616208165837391597880718117452179760944600764162367586612512298926188979202799302849037493919246339851338296882274074290770737165762560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * (1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 : Int) = (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 1 * 2942209614905057032585887616208165837391597880718117452179760944600764162367586612512298926188979202799302849037493919246339851338296882274074290770737165762560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2)))) = N3.frac (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731) (1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G016082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G016082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377014902083 : Int) * 1099511627776 - (754029804165 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754029804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754029804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754029804165 : Int) = (1 : Int) * 1099511627776 * (754029804165 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) / q11EdgeS000G016082P04LogDown) = N3.frac (1) (754029804165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1159546320911058878517148315567205035380518804459098854368207787015406552726973472992897434879575824307287909927278148885415106608908466056 : Int) * 1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 - (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565) * (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) = (-11652590737391027508705771104542445333310861036358713651593750657102180429743810117499022534769543638419363302984072917082211378267306554056581631642814634875463 : Int) * 3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 * 1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) = N3.frac (-11652590737391027508705771104542445333310861036358713651593750657102180429743810117499022534769543638419363302984072917082211378267306554056581631642814634875463) (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11652590737391027508705771104542445333310861036358713651593750657102180429743810117499022534769543638419363302984072917082211378267306554056581631642814634875463 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) * (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Int) = (2973030046992571799815483404430149700512564217637619631466566177796794546401057159119177806383459596429815290373023066391513187286782333799875793485848779266780712960325607017 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogK : Rat) * L2.lo)) = N3.frac (2973030046992571799815483404430149700512564217637619631466566177796794546401057159119177806383459596429815290373023066391513187286782333799875793485848779266780712960325607017) (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1159546320911058878517148315567205035380518804459098854368207787015406552726973472992897434879575824307287909927278148885415106608908466056 : Int) * 1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 + (998912949945014203545855578461033168630209022244212981299360433883313219030792821707918074700981293675284760239096140748316987721236203672751697226731 : Int) * 3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565) * (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) = (-11652590695436683611015174555616511037947467953889934717336805442529042206644654918205724023036984500978148968622112987040173466837993069764661077387243351352761 : Int) * 3074174523251736350594814893200216811469016489266975783752376958062657389151771492597374741608091494665752543890723386400754417300007866565 * 1471104807452528516292943808104082918695798940359058726089880472300382081183793306256149463094489601399651424518746959623169925669148441137037145385368582881280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) = N3.frac (-11652590695436683611015174555616511037947467953889934717336805442529042206644654918205724023036984500978148968622112987040173466837993069764661077387243351352761) (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754029804165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11652590695436683611015174555616511037947467953889934717336805442529042206644654918205724023036984500978148968622112987040173466837993069764661077387243351352761 : Int) * 754029804165 + (1 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) * (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) = (-11652590695395712815449986369004863828868098523826244792174336140989231911342004885316676040518927135689303149529353200366557683142870105992055574062340464616889 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 * 754029804165 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) / q11EdgeS000G016082P04LogDown)) = N3.frac (-11652590695395712815449986369004863828868098523826244792174336140989231911342004885316676040518927135689303149529353200366557683142870105992055574062340464616889) (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11652590695395712815449986369004863828868098523826244792174336140989231911342004885316676040518927135689303149529353200366557683142870105992055574062340464616889 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880) * (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Int) = (2973030050997557103056981506375129149033898498841160466084623244867567574288170750505873910591484176583549347885753500806800114982459501727493743396830759093357857593254977943 : Int) * 30893200956503098842151819970185741292611777747540233247887489918308023704859659431379138724984281629392679914893686152086568439052117263877780053092740240506880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) / q11EdgeS000G016082P04LogDown)) + ((q11EdgeS000G016082P04LogK : Rat) * L2.hi)) = N3.frac (2973030050997557103056981506375129149033898498841160466084623244867567574288170750505873910591484176583549347885753500806800114982459501727493743396830759093357857593254977943) (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109522538582 : Int) * 2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 ≤ (2973030046992571799815483404430149700512564217637619631466566177796794546401057159119177806383459596429815290373023066391513187286782333799875793485848779266780712960325607017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1642199474753303743704981148628506597920654327298994375826720230136407683991383788616775417396807594848292275962182491521022922826852308812525338286204254249427878236957704192 rfl
  have hInt115 : (2973030046992571799815483404430149700512564217637619631466566177796794546401057159119177806383459596429815290373023066391513187286782333799875793485848779266780712960325607017 : Int) * 1099511627776 < ((1109522538582 : Int)+1) * 2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304005755626096399169910129656113810386590712406304357683057784838951632344261832814493153024819605220437116556212565402516089991686096022010265531996833750572121763042295807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogK : Rat) * L2.lo))) = N3.frac (1109522538582) 1099511627776 := root129_rdn_cert (1109522538582 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109522540078 : Int)-1) * 2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 < (2973030050997557103056981506375129149033898498841160466084623244867567574288170750505873910591484176583549347885753500806800114982459501727493743396830759093357857593254977943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593290043566637448081265147680047968125423413662924836154647928770736602000746357273092083315261392529292247209313039598218425804849734041628567798608176039782516322906144767 rfl
  have hInt119 : (2973030050997557103056981506375129149033898498841160466084623244867567574288170750505873910591484176583549347885753500806800114982459501727493743396830759093357857593254977943 : Int) * 1099511627776 ≤ (1109522540078 : Int) * 2946205230379400142874891278284620408307245039705298733509778014975359316335645621431268570421627200068729392518395056923539012818538404834535603818201088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2352915186812762694793626130604572440181821626042373897355130086204622714334899264158176487106365807539437145309082017325320587013688670792907036019592911960217483677093855232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) / q11EdgeS000G016082P04LogDown)) + ((q11EdgeS000G016082P04LogK : Rat) * L2.hi))) = N3.frac (1109522540078) 1099511627776 := root129_rup_cert (1109522540078 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P04LogPositive.lo = N3.frac (554761269291) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G016082P04LogPositive.hi = N3.frac (554761270039) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109522538582 : Int) * 549755813888 = (554761269291 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogK : Rat) * L2.lo))) = q11EdgeS000G016082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109522540078 : Int) * 549755813888 = (554761270039 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P04LogY * q11EdgeS000G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P04LogY) * q11EdgeS000G016082P04LogP6) / ((1 : Rat) - (q11EdgeS000G016082P04LogY ^ 2))))) + ((q11EdgeS000G016082P04LogUp - q11EdgeS000G016082P04LogDown) / q11EdgeS000G016082P04LogDown)) + ((q11EdgeS000G016082P04LogK : Rat) * L2.hi))) = q11EdgeS000G016082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P04LogValue : QI := ⟨((554761269291 : Rat) / 549755813888), ((554761270039 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082P04LogValue_exact : logI q11EdgeS000G016082P04LogArgument = q11EdgeS000G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P04LogArgument q11EdgeS000G016082P04LogK q11EdgeS000G016082P04LogPositive q11EdgeS000G016082P04LogValue q11EdgeS000G016082P04LogK_exact q11EdgeS000G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04LogArgument = N3.frac (68600582072197823301529262402743752799734521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (68600582072197823301529262402743752799734521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68600582072197823301529262402743752799734520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P04LogPositive.lo = N3.frac (554761269291) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G016082P04LogPositive.hi = N3.frac (554761270039) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G016082P04LogValue.lo = N3.frac (554761269291) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G016082P04LogValue.hi = N3.frac (554761270039) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554761269291 : Int) * 549755813888 = (554761269291 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G016082P04LogPositive.lo = q11EdgeS000G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554761270039 : Int) * 549755813888 = (554761270039 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G016082P04LogPositive.hi = q11EdgeS000G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P04AtanMagnitude : Rat := ((8281279053376864395211 : Rat) / 144911394650000000000)
def q11EdgeS000G016082P04AtanReduced : Rat := ((144911394650000000000 : Rat) / 8281279053376864395211)
def q11EdgeS000G016082P04AtanRatio : Rat := ((144911394650000000000 : Rat) / 8281279053376864395211)
def q11EdgeS000G016082P04AtanDown : Rat := ((150312457 : Rat) / 8589934592)
def q11EdgeS000G016082P04AtanUp : Rat := ((19239994497 : Rat) / 1099511627776)
def q11EdgeS000G016082P04AtanIndex : Nat := 0
theorem q11EdgeS000G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P04AtanArgument = q11EdgeS000G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P04AtanArgument = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (8281279053376864395211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281279053376864395211 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P04AtanMagnitude = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281279053376864395211 : Int) * 144911394650000000000 = (8281279053376864395211 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P04AtanArgument = q11EdgeS000G016082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P04AtanMagnitude = q11EdgeS000G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P04AtanMagnitude = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (8281279053376864395211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8136367658726864395210 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (8281279053376864395211 : Int) = (144911394650000000000 : Int) * 1 * (8281279053376864395211 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P04AtanMagnitude) = N3.frac (144911394650000000000) (8281279053376864395211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P04AtanReduced = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hInt14 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 8281279053376864395211 = (144911394650000000000 : Int) * 8281279053376864395211 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P04AtanMagnitude) = q11EdgeS000G016082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P04AtanIndex_exact : atIdx q11EdgeS000G016082P04AtanReduced = q11EdgeS000G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P04AtanReduced = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281279053376864395211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281279053376864395210 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 8281279053376864395211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7121987896176864395210 rfl
  have hBridge13 : q11EdgeS000G016082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P04AtanIndex]
theorem q11EdgeS000G016082P04AtanRatio_exact : (q11EdgeS000G016082P04AtanReduced - (q11EdgeS000G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P04AtanReduced * ((q11EdgeS000G016082P04AtanIndex : Rat) / 4)) = q11EdgeS000G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P04AtanReduced = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 8281279053376864395211) * (8281279053376864395211 : Int) = (144911394650000000000 : Int) * 8281279053376864395211 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P04AtanReduced - ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (8281279053376864395211) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281279053376864395211 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P04AtanReduced * ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P04AtanReduced * ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (8281279053376864395211 : Int) = (144911394650000000000 : Int) * 8281279053376864395211 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P04AtanReduced - ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P04AtanReduced * ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (8281279053376864395211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P04AtanRatio = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hInt35 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281279053376864395211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 8281279053376864395211 = (144911394650000000000 : Int) * 8281279053376864395211 := rfl
  have hBridge38 : ((q11EdgeS000G016082P04AtanReduced - ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P04AtanReduced * ((q11EdgeS000G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P04AtanDown_exact : rdn q11EdgeS000G016082P04AtanRatio = q11EdgeS000G016082P04AtanDown := by
  have hBridge1 : q11EdgeS000G016082P04AtanRatio = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hInt2 : 0 < (8281279053376864395211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19239994496 : Int) * 8281279053376864395211 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8100876620801991241344 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((19239994496 : Int)+1) * 8281279053376864395211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180402432574873153866 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P04AtanRatio) = N3.frac (19239994496) 1099511627776 := root129_rdn_cert (19239994496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19239994496 : Int) * 8589934592 = (150312457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P04AtanRatio) = q11EdgeS000G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P04AtanUp_exact : rup q11EdgeS000G016082P04AtanRatio = q11EdgeS000G016082P04AtanUp := by
  have hBridge1 : q11EdgeS000G016082P04AtanRatio = N3.frac (144911394650000000000) (8281279053376864395211) := rfl
  have hInt2 : 0 < (8281279053376864395211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19239994497 : Int)-1) * 8281279053376864395211 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8100876620801991241343 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (19239994497 : Int) * 8281279053376864395211 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180402432574873153867 rfl
  have hBridge5 : (rup q11EdgeS000G016082P04AtanRatio) = N3.frac (19239994497) 1099511627776 := root129_rup_cert (19239994497 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P04AtanUp = N3.frac (19239994497) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19239994497 : Int) * 1099511627776 = (19239994497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P04AtanRatio) = q11EdgeS000G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P04AtanH0 : Rat := ((7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS000G016082P04AtanH1 : Rat := ((34231116151986302631060015685290516060708387838442670049711932529005890201103953147 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS000G016082P04AtanH2 : Rat := ((278341139460192924091948545432480251417507956387667042805568117 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS000G016082P04AtanH3 : Rat := ((538878932295528572489310408030464519681695 : Rat) / (693 * 2 ^ 132))
def q11EdgeS000G016082P04AtanH4 : Rat := ((811453394730655879463 : Rat) / (99 * 2 ^ 66))
def q11EdgeS000G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P04AtanP1 : Rat := ((22593834729376849 : Rat) / (1 * 2 ^ 66))
def q11EdgeS000G016082P04AtanP2 : Rat := ((510481367778395431488719857168801 : Rat) / (1 * 2 ^ 132))
def q11EdgeS000G016082P04AtanP3 : Rat := ((11533731656011306668830699420613468238544134488049 : Rat) / (1 * 2 ^ 198))
def q11EdgeS000G016082P04AtanP4 : Rat := ((260591226848901417471732563297658937419115687087555250191407777601 : Rat) / (1 * 2 ^ 264))
def q11EdgeS000G016082P04AtanP5 : Rat := ((5887755111349629624816940214707642209403413112294959003044171051441563934710159249 : Rat) / (1 * 2 ^ 330))
def q11EdgeS000G016082P04AtanP6 : Rat := ((133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS000G016082P04AtanH6_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 6 0 = q11EdgeS000G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P04AtanH5_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 5 1 = q11EdgeS000G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22593834729376849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH6)) = q11EdgeS000G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 5 0 q11EdgeS000G016082P04AtanH6 q11EdgeS000G016082P04AtanH5 q11EdgeS000G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b5f0228f2faf89e : q11EdgeS000G016082P04AtanH4 = N3.frac (811453394730655879463) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanH4_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 4 2 = q11EdgeS000G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH4 = N3.frac (811453394730655879463) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_8b5f0228f2faf89e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22593834729376849 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-22593834729376849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH5) = N3.frac (-22593834729376849) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-22593834729376849 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811453394730655879463 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH5)) = N3.frac (811453394730655879463) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811453394730655879463 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811453394730655879463 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH5)) = q11EdgeS000G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 4 1 q11EdgeS000G016082P04AtanH5 q11EdgeS000G016082P04AtanH4 q11EdgeS000G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_989e056afe17796f : q11EdgeS000G016082P04AtanH3 = N3.frac (538878932295528572489310408030464519681695) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanH3_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 3 3 = q11EdgeS000G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH3 = N3.frac (538878932295528572489310408030464519681695) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_989e056afe17796f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH4 = N3.frac (811453394730655879463) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_8b5f0228f2faf89e
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22593834729376849 : Int) * (811453394730655879463 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-18333843891136233810710020208046752087 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH4) = N3.frac (-18333843891136233810710020208046752087) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-18333843891136233810710020208046752087 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538878932295528572489310408030464519681695 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH4)) = N3.frac (538878932295528572489310408030464519681695) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538878932295528572489310408030464519681695 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538878932295528572489310408030464519681695 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH4)) = q11EdgeS000G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 3 2 q11EdgeS000G016082P04AtanH4 q11EdgeS000G016082P04AtanH3 q11EdgeS000G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9216c1a43eefce18 : q11EdgeS000G016082P04AtanH2 = N3.frac (278341139460192924091948545432480251417507956387667042805568117) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanH2_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 2 4 = q11EdgeS000G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH2 = N3.frac (278341139460192924091948545432480251417507956387667042805568117) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_9216c1a43eefce18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH3 = N3.frac (538878932295528572489310408030464519681695) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_989e056afe17796f
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-22593834729376849 : Int) * (538878932295528572489310408030464519681695 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-12175341535428229139277413125233893892742457040363182079055 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH3) = N3.frac (-12175341535428229139277413125233893892742457040363182079055) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-12175341535428229139277413125233893892742457040363182079055 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278341139460192924091948545432480251417507956387667042805568117 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH3)) = N3.frac (278341139460192924091948545432480251417507956387667042805568117) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278341139460192924091948545432480251417507956387667042805568117 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278341139460192924091948545432480251417507956387667042805568117 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH3)) = q11EdgeS000G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 2 3 q11EdgeS000G016082P04AtanH3 q11EdgeS000G016082P04AtanH2 q11EdgeS000G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cb481739c937285 : q11EdgeS000G016082P04AtanH1 = N3.frac (34231116151986302631060015685290516060708387838442670049711932529005890201103953147) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanH1_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 1 5 = q11EdgeS000G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH1 = N3.frac (34231116151986302631060015685290516060708387838442670049711932529005890201103953147) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2cb481739c937285
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH2 = N3.frac (278341139460192924091948545432480251417507956387667042805568117) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_9216c1a43eefce18
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22593834729376849 : Int) * (278341139460192924091948545432480251417507956387667042805568117 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-6288793703350031781453162078324533346481227493931925474885910453863970832323333 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH2) = N3.frac (-6288793703350031781453162078324533346481227493931925474885910453863970832323333) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-6288793703350031781453162078324533346481227493931925474885910453863970832323333 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34231116151986302631060015685290516060708387838442670049711932529005890201103953147 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH2)) = N3.frac (34231116151986302631060015685290516060708387838442670049711932529005890201103953147) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34231116151986302631060015685290516060708387838442670049711932529005890201103953147 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34231116151986302631060015685290516060708387838442670049711932529005890201103953147 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH2)) = q11EdgeS000G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 1 4 q11EdgeS000G016082P04AtanH2 q11EdgeS000G016082P04AtanH1 q11EdgeS000G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_45c99d3316ec0c78 : q11EdgeS000G016082P04AtanH0 = N3.frac (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanH0_exact : hsum (-q11EdgeS000G016082P04AtanDown ^ 2) 0 6 = q11EdgeS000G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge8 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (-22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P04AtanH0 = N3.frac (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_45c99d3316ec0c78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P04AtanH1 = N3.frac (34231116151986302631060015685290516060708387838442670049711932529005890201103953147) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2cb481739c937285
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22593834729376849 : Int) * (34231116151986302631060015685290516060708387838442670049711932529005890201103953147 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-773412180940080928608707742633813932077751491172769135093198899385121973932886631468273265802493803 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH1) = N3.frac (-773412180940080928608707742633813932077751491172769135093198899385121973932886631468273265802493803) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-773412180940080928608707742633813932077751491172769135093198899385121973932886631468273265802493803 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH1)) = N3.frac (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P04AtanDown ^ 2)) * q11EdgeS000G016082P04AtanH1)) = q11EdgeS000G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P04AtanDown ^ 2) 0 5 q11EdgeS000G016082P04AtanH1 q11EdgeS000G016082P04AtanH0 q11EdgeS000G016082P04AtanH1_exact hBridge33
theorem q11EdgeS000G016082P04AtanP0_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01317e6efe889a23 : q11EdgeS000G016082P04AtanP1 = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP1_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP1 = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_01317e6efe889a23
  have hBridge2 : q11EdgeS000G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP0 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22593834729376849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (22593834729376849 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP0 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 0 q11EdgeS000G016082P04AtanP0 q11EdgeS000G016082P04AtanP1 q11EdgeS000G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb0f8e3546f4b7f1 : q11EdgeS000G016082P04AtanP2 = N3.frac (510481367778395431488719857168801) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP2_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP2 = N3.frac (510481367778395431488719857168801) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_bb0f8e3546f4b7f1
  have hBridge2 : q11EdgeS000G016082P04AtanP1 = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_01317e6efe889a23
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22593834729376849 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (510481367778395431488719857168801 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP1 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (510481367778395431488719857168801) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510481367778395431488719857168801 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (510481367778395431488719857168801 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP1 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 1 q11EdgeS000G016082P04AtanP1 q11EdgeS000G016082P04AtanP2 q11EdgeS000G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25e85032417057e4 : q11EdgeS000G016082P04AtanP3 = N3.frac (11533731656011306668830699420613468238544134488049) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP3_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP3 = N3.frac (11533731656011306668830699420613468238544134488049) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_25e85032417057e4
  have hBridge2 : q11EdgeS000G016082P04AtanP2 = N3.frac (510481367778395431488719857168801) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_bb0f8e3546f4b7f1
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510481367778395431488719857168801 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (11533731656011306668830699420613468238544134488049 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP2 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (11533731656011306668830699420613468238544134488049) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11533731656011306668830699420613468238544134488049 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (11533731656011306668830699420613468238544134488049 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP2 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 2 q11EdgeS000G016082P04AtanP2 q11EdgeS000G016082P04AtanP3 q11EdgeS000G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ed3ee5267ad4ff8 : q11EdgeS000G016082P04AtanP4 = N3.frac (260591226848901417471732563297658937419115687087555250191407777601) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP4_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP4 = N3.frac (260591226848901417471732563297658937419115687087555250191407777601) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2ed3ee5267ad4ff8
  have hBridge2 : q11EdgeS000G016082P04AtanP3 = N3.frac (11533731656011306668830699420613468238544134488049) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_25e85032417057e4
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11533731656011306668830699420613468238544134488049 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (260591226848901417471732563297658937419115687087555250191407777601 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP3 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (260591226848901417471732563297658937419115687087555250191407777601) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260591226848901417471732563297658937419115687087555250191407777601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (260591226848901417471732563297658937419115687087555250191407777601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP3 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 3 q11EdgeS000G016082P04AtanP3 q11EdgeS000G016082P04AtanP4 q11EdgeS000G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f39b76fd29f7621f : q11EdgeS000G016082P04AtanP5 = N3.frac (5887755111349629624816940214707642209403413112294959003044171051441563934710159249) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP5_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP5 = N3.frac (5887755111349629624816940214707642209403413112294959003044171051441563934710159249) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_f39b76fd29f7621f
  have hBridge2 : q11EdgeS000G016082P04AtanP4 = N3.frac (260591226848901417471732563297658937419115687087555250191407777601) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2ed3ee5267ad4ff8
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260591226848901417471732563297658937419115687087555250191407777601 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (5887755111349629624816940214707642209403413112294959003044171051441563934710159249 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP4 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (5887755111349629624816940214707642209403413112294959003044171051441563934710159249) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5887755111349629624816940214707642209403413112294959003044171051441563934710159249 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (5887755111349629624816940214707642209403413112294959003044171051441563934710159249 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP4 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 4 q11EdgeS000G016082P04AtanP4 q11EdgeS000G016082P04AtanP5 q11EdgeS000G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b70b413f6cb99a86 : q11EdgeS000G016082P04AtanP6 = N3.frac (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanP6_exact : (q11EdgeS000G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P04AtanP6 = N3.frac (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_b70b413f6cb99a86
  have hBridge2 : q11EdgeS000G016082P04AtanP5 = N3.frac (5887755111349629624816940214707642209403413112294959003044171051441563934710159249) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_f39b76fd29f7621f
  have hBridge3 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150312457 : Int) * (150312457 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (22593834729376849 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P04AtanDown ^ 2) = (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanDown) := pow_two q11EdgeS000G016082P04AtanDown
  have hBridge10 : (q11EdgeS000G016082P04AtanDown ^ 2) = N3.frac (22593834729376849) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5887755111349629624816940214707642209403413112294959003044171051441563934710159249 : Int) * (22593834729376849 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P04AtanP5 * (q11EdgeS000G016082P04AtanDown ^ 2)) = N3.frac (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P04AtanP5 * (q11EdgeS000G016082P04AtanDown ^ 2)) = q11EdgeS000G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P04AtanDown ^ 2) 5 q11EdgeS000G016082P04AtanP5 q11EdgeS000G016082P04AtanP6 q11EdgeS000G016082P04AtanP5_exact hBridge19
def q11EdgeS000G016082P04AtanSeries : QI := ⟨((1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Rat) / (45045 * 2 ^ 429)), ((1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G016082P04AtanShifted : QI := ⟨((1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Rat) / (45045 * 2 ^ 429)), ((1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G016082P04AtanPositive : QI := ⟨((1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Rat) / (859165191650390625 * 2 ^ 429)), ((1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Rat) / (859165191650390625 * 2 ^ 429))⟩
def q11EdgeS000G016082P04AtanValue : QI := ⟨((853935397553 : Rat) / 549755813888), ((426967698777 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_80bbb1b87b5b03c9 : q11EdgeS000G016082P04AtanSeries.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d96efa9260a7c350 : q11EdgeS000G016082P04AtanSeries.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanSeries_exact : atser q11EdgeS000G016082P04AtanRatio = q11EdgeS000G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P04AtanRatio q11EdgeS000G016082P04AtanDown q11EdgeS000G016082P04AtanUp q11EdgeS000G016082P04AtanH0 q11EdgeS000G016082P04AtanP6 q11EdgeS000G016082P04AtanSeries
    q11EdgeS000G016082P04AtanDown_exact q11EdgeS000G016082P04AtanUp_exact q11EdgeS000G016082P04AtanH0_exact q11EdgeS000G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04AtanDown = N3.frac (150312457) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G016082P04AtanUp = N3.frac (19239994497) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P04AtanH0 = N3.frac (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_45c99d3316ec0c78
  have hBridge7 : q11EdgeS000G016082P04AtanP6 = N3.frac (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_b70b413f6cb99a86
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (150312457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150312457 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (150312457 : Int) * (7578050349192196237022111509219924217016654326553808323080201952311102020251904687338004885119079006357 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (1139075367256786981612947944278824962413574521743983271749234963508078573041727552483592303760251503022639289149 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) = N3.frac (1139075367256786981612947944278824962413574521743983271749234963508078573041727552483592303760251503022639289149) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (150312457 : Int) * (133026965912877318504433220665060882235497485806675288442565851628415045558692986516408347323826401 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) = N3.frac (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat)) = N3.frac (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1139075367256786981612947944278824962413574521743983271749234963508078573041727552483592303760251503022639289149 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) - ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat))) = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1139075367256786981612947944278824962413574521743983271749234963508078573041727552483592303760251503022639289149 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (19995610093619837683972922790588475263405279708923989606985776542564516513694080511949209501553720975777257 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1092636052583538647063172101158591655767661499277558242463931080748621560663813667248460184180303173456477939578967244559224807364273 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) + ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat))) = N3.frac (1092636052583538647063172101158591655767661499277558242463931080748621560663813667248460184180303173456477939578967244559224807364273) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19239994497 : Int) * 8589934592 - (150312457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS000G016082P04AtanUp - q11EdgeS000G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1092636052583538647063172101158591655767661499277558242463931080748621560663813667248460184180303173456477939578967244559224807364273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) + ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P04AtanUp - q11EdgeS000G016082P04AtanDown)) = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P04AtanSeries.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_80bbb1b87b5b03c9
  have hBridge52 : q11EdgeS000G016082P04AtanSeries.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d96efa9260a7c350
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) - ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat))) = q11EdgeS000G016082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanH0) + ((q11EdgeS000G016082P04AtanDown * q11EdgeS000G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P04AtanUp - q11EdgeS000G016082P04AtanDown)) = q11EdgeS000G016082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de48d930642388c6 : q11EdgeS000G016082P04AtanShifted.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a3b07d10f8a9232 : q11EdgeS000G016082P04AtanShifted.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanShifted_exact : atanS q11EdgeS000G016082P04AtanReduced = q11EdgeS000G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P04AtanReduced q11EdgeS000G016082P04AtanRatio q11EdgeS000G016082P04AtanIndex q11EdgeS000G016082P04AtanSeries q11EdgeS000G016082P04AtanShifted
    q11EdgeS000G016082P04AtanIndex_exact q11EdgeS000G016082P04AtanRatio_exact q11EdgeS000G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04AtanSeries.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_80bbb1b87b5b03c9
  have hBridge5 : q11EdgeS000G016082P04AtanSeries.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d96efa9260a7c350
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P04AtanSeries.lo) = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P04AtanSeries.hi) = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P04AtanShifted.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_de48d930642388c6
  have hBridge17 : q11EdgeS000G016082P04AtanShifted.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_4a3b07d10f8a9232
  have hInt18 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P04AtanSeries.lo) = q11EdgeS000G016082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P04AtanSeries.hi) = q11EdgeS000G016082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a05944cb117b1393 : q11EdgeS000G016082P04AtanPositive.lo = N3.frac (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ec4aa49d88c2194 : q11EdgeS000G016082P04AtanPositive.hi = N3.frac (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P04AtanPositive_exact : atanP q11EdgeS000G016082P04AtanMagnitude = q11EdgeS000G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P04AtanMagnitude q11EdgeS000G016082P04AtanReduced q11EdgeS000G016082P04AtanShifted q11EdgeS000G016082P04AtanPositive
    q11EdgeS000G016082P04AtanReduced_exact q11EdgeS000G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04AtanMagnitude = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (8281279053376864395211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8136367658726864395210 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P04AtanShifted.lo = N3.frac (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_de48d930642388c6
  have hBridge24 : q11EdgeS000G016082P04AtanShifted.hi = N3.frac (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_4a3b07d10f8a9232
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (1092636052640334274874902959274339155329612509960752381837950794193668948708429620438767123444020153406919252380251550409572664219313 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Int) * 100000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P04AtanShifted.hi) = N3.frac (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (1092636052583538647063033531580642870292511566922619464330355682160238717415837255817020212080863273478530131557121477272862670973263 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Int) * 200000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P04AtanShifted.lo) = N3.frac (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P04AtanPositive.lo = N3.frac (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a05944cb117b1393
  have hBridge46 : q11EdgeS000G016082P04AtanPositive.hi = N3.frac (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0ec4aa49d88c2194
  have hInt47 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P04AtanShifted.hi) = q11EdgeS000G016082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P04AtanShifted.lo) = q11EdgeS000G016082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P04AtanValue_exact : atanI q11EdgeS000G016082P04AtanArgument = q11EdgeS000G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P04AtanArgument q11EdgeS000G016082P04AtanMagnitude q11EdgeS000G016082P04AtanPositive q11EdgeS000G016082P04AtanValue
    q11EdgeS000G016082P04AtanMagnitude_exact q11EdgeS000G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04AtanArgument = N3.frac (8281279053376864395211) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (8281279053376864395211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281279053376864395211 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P04AtanPositive.lo = N3.frac (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a05944cb117b1393
  have hBridge10 : q11EdgeS000G016082P04AtanPositive.hi = N3.frac (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0ec4aa49d88c2194
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707870795106 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) ≤ (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41406124145155246891313502244545632790613015121473664988462137302673676860870114589048680408283391360643478005250237582732498564152645642075766784 rfl
  have hInt13 : (1850120430552810705605970634823551216365991334267328075519528462165735545162122137067129213154969776626423402311576387195540930887565596406933903059 : Int) * 1099511627776 < ((1707870795106 : Int)+1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1149684520421114678700247499768901226772206542643568235918618062022750677788715668318777238961995608877746367821436849409875962235847354357924233215 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P04AtanPositive.lo) = N3.frac (1707870795106) 1099511627776 := root129_rdn_cert (1707870795106 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707870795108 : Int)-1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) < (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41406130696151328745780492771220127433891549517267826424753107210421153141921464885496422839470582127238385703449065300378530767365871714265202687 rfl
  have hInt17 : (1850120430553893996242493055585095950336850387122818682419950193774778463851162855076957989579156824497116194033502742392974449506920627606057101613 : Int) * 1099511627776 ≤ (1707870795108 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1149684513870118596845780509242226732128928008247774074482327092115003201507664318022329496530808418111151460123238021692229930032634128285734797312 rfl
  have hBridge18 : (rup q11EdgeS000G016082P04AtanPositive.hi) = N3.frac (1707870795108) 1099511627776 := root129_rup_cert (1707870795108 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P04AtanValue.lo = N3.frac (853935397553) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G016082P04AtanValue.hi = N3.frac (426967698777) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707870795106 : Int) * 549755813888 = (853935397553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P04AtanPositive.lo) = q11EdgeS000G016082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707870795108 : Int) * 274877906944 = (426967698777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P04AtanPositive.hi) = q11EdgeS000G016082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P04 : EV := ⟨⟨((-426305696009 : Rat) / 549755813888), ((-426305695389 : Rat) / 549755813888)⟩, ⟨((554761269291 : Rat) / 1099511627776), ((554761270039 : Rat) / 1099511627776)⟩, ⟨((853935397553 : Rat) / 549755813888), ((426967698777 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G016082P04AtU_exact : edge q11EdgeS000G016082P04U q11EdgeS000G016082Y = q11EdgeS000G016082P04 := by
  refine q11Edge082_exact q11EdgeS000G016082P04U q11EdgeS000G016082Y q11EdgeS000G016082P04LogArgument q11EdgeS000G016082P04AtanArgument q11EdgeS000G016082P04LogValue q11EdgeS000G016082P04AtanValue q11EdgeS000G016082P04
    q11EdgeS000G016082P04LogArgument_exact q11EdgeS000G016082P04AtanArgument_exact q11EdgeS000G016082P04LogValue_exact q11EdgeS000G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P04U = N3.frac (8281279053376864395211) (5000800873831521445000) := rfl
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
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (8281279053376864395211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281279053376864395211 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P04LogValue.lo = N3.frac (554761269291) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G016082P04LogValue.hi = N3.frac (554761270039) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554761269291 : Int) * (1099511627776 : Int) = (554761269291 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) = N3.frac (554761269291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554761270039 : Int) * (1099511627776 : Int) = (554761270039 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) = N3.frac (554761270039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P04AtanValue.lo = N3.frac (853935397553) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G016082P04AtanValue.hi = N3.frac (426967698777) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554761269291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544750358485 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544750358485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099687741794027869194120331264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281279053376864395211 : Int) * (-544750358485 : Int) * (1099687741794027869194120331264000 : Int) = (-902245946608273665819284993443067 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (-902245946608273665819284993443067) (1099687741794027869194120331264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (853935397553 : Int) * (4295655241382921364039532544 : Int) = (193351514688136605142890625 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.lo) = N3.frac (193351514688136605142890625) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099687741794027869194120331264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099687741794027869194120331264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-902245946608273665819284993443067 : Int) * 4295655241382921364039532544 + (193351514688136605142890625 : Int) * 1099687741794027869194120331264000) * (1099687741794027869194120331264000 : Int) = (-852747958848110694902704993443067 : Int) * 1099687741794027869194120331264000 * 4295655241382921364039532544 := rfl
  have hBridge57 : ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.lo)) = N3.frac (-852747958848110694902704993443067) (1099687741794027869194120331264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554761270039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544750357737 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544750357737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281279053376864395211 : Int) * (-544750357737 : Int) * (5498438708970139345970601656320000 : Int) = (-4511229726846971597170530399597507 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4511229726846971597170530399597507) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (426967698777 : Int) * (2147827620691460682019766272 : Int) = (96675757344181514598515625 : Int) * 1000160174766304289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.hi) = N3.frac (96675757344181514598515625) (2147827620691460682019766272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4511229726846971597170530399597507 : Int) * 2147827620691460682019766272 + (96675757344181514598515625 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (-4263739788045866919798330399597507 : Int) * 5498438708970139345970601656320000 * 2147827620691460682019766272 := rfl
  have hBridge77 : ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.hi)) = N3.frac (-4263739788045866919798330399597507) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099687741794027869194120331264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-852611392018 : Int) * 1099687741794027869194120331264000 ≤ (-852747958848110694902704993443067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389406097977682213884321498923008 rfl
  have hInt80 : (-852747958848110694902704993443067 : Int) * 1099511627776 < ((-852611392018 : Int)+1) * 1099687741794027869194120331264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710281643816345655309798832340991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.lo))) = N3.frac (-852611392018) 1099511627776 := root129_rdn_cert (-852611392018 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-852611390778 : Int)-1) * 5498438708970139345970601656320000 < (-4263739788045866919798330399597507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511367412890628533876718271725567 rfl
  have hInt84 : (-4263739788045866919798330399597507 : Int) * 1099511627776 ≤ (-852611390778 : Int) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4987071296079510812093883384594432 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.hi))) = N3.frac (-852611390778) 1099511627776 := root129_rup_cert (-852611390778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P04.g.lo = N3.frac (-426305696009) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-852611392018 : Int) * 549755813888 = (-426305696009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.lo))) = q11EdgeS000G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P04.g.hi = N3.frac (-426305695389) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-852611390778 : Int) * 549755813888 = (-426305695389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P04AtanValue.hi))) = q11EdgeS000G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P04.l.lo = N3.frac (554761269291) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554761269291 : Int) * 1099511627776 = (554761269291 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.lo) = q11EdgeS000G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P04.l.hi = N3.frac (554761270039) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554761270039 : Int) * 1099511627776 = (554761270039 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P04LogValue.hi) = q11EdgeS000G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P04.a.lo = N3.frac (853935397553) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853935397553 : Int) * 549755813888 = (853935397553 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G016082P04AtanValue.lo = q11EdgeS000G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P04.a.hi = N3.frac (426967698777) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426967698777 : Int) * 274877906944 = (426967698777 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G016082P04AtanValue.hi = q11EdgeS000G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P04_exact : edge (q11EdgeS000G016082X - pinnedEdge 4) q11EdgeS000G016082Y = q11EdgeS000G016082P04 := by
  rw [q11EdgeS000G016082P04U_exact]
  exact q11EdgeS000G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
