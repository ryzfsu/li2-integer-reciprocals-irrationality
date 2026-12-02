/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082E0U : Rat := ((11909745459522814180769 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082E0LogArgument : Rat := ((163184082040997462567204640423555160609431361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082E0AtanArgument : Rat := ((11909745459522814180769 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082E0U_exact : q11EdgeS004G022082X = q11EdgeS004G022082E0U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082E0U = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11909745459522814180769 : Int) * 5813945009834792405000 = (11909745459522814180769 : Int) * 5813945009834792405000 := rfl
  have hBridge6 : q11EdgeS004G022082X = q11EdgeS004G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G022082E0LogArgument_exact : q11EdgeS004G022082E0U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082E0LogArgument := by
  have hBridge1 : q11EdgeS004G022082E0U = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11909745459522814180769 : Int) * (11909745459522814180769 : Int) * (33801956577382884354898591649445684025000000 : Int) = (141842036910624288311902140423555160609431361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082E0U * q11EdgeS004G022082E0U) = N3.frac (141842036910624288311902140423555160609431361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0U ^ 2) = (q11EdgeS004G022082E0U * q11EdgeS004G022082E0U) := pow_two q11EdgeS004G022082E0U
  have hBridge8 : (q11EdgeS004G022082E0U ^ 2) = N3.frac (141842036910624288311902140423555160609431361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((141842036910624288311902140423555160609431361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082E0U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082E0LogArgument = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 = (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082E0U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082E0AtanArgument_exact : q11EdgeS004G022082E0U / q11EdgeS004G022082Y = q11EdgeS004G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G022082E0U = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11909745459522814180769 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (11909745459522814180769 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082E0U / q11EdgeS004G022082Y) = N3.frac (11909745459522814180769) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082E0AtanArgument = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11909745459522814180769 : Int) * 4619745136950000000000 = (11909745459522814180769 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082E0U / q11EdgeS004G022082Y) = q11EdgeS004G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082E0LogK : Int := 2
def q11EdgeS004G022082E0LogDown : Rat := ((1327014867181 : Rat) / 1099511627776)
def q11EdgeS004G022082E0LogUp : Rat := ((663507433591 : Rat) / 549755813888)
def q11EdgeS004G022082E0LogY : Rat := ((227503239405 : Rat) / 2426526494957)
theorem q11EdgeS004G022082E0LogK_exact : logRed q11EdgeS004G022082E0LogArgument = q11EdgeS004G022082E0LogK := by
  have hBridge1 : q11EdgeS004G022082E0LogArgument = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6422177276708978664471032205682092608877759 : Int) * 163184082040997462567204640423555160609431361 + (31004036739859299193097319579702203437270294 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082E0LogArgument.num = (163184082040997462567204640423555160609431361 : Int) ∧ q11EdgeS004G022082E0LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-6422177276708978664471032205682092608877759) (31004036739859299193097319579702203437270294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 163184082040997462567204640423555160609431361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (163184082040997462567204640423555160609431361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 163184082040997462567204640423555160609431361 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163184082040997462567204640423555160609431361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082E0LogArgument / pow2z (2 : Int)) = N3.frac (163184082040997462567204640423555160609431361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (135207826309531537419594366597782736100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135207826309531537419594366597782736099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (163184082040997462567204640423555160609431361 : Int) * 3 ≤ (4 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51279059115133761976763545120465462571705917 rfl
  have hBridge42 : (q11EdgeS004G022082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (135207826309531537419594366597782736100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135207826309531537419594366597782736099999999 rfl
  have hInt45 : (2 : Int) * 135207826309531537419594366597782736100000000 ≤ (163184082040997462567204640423555160609431361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219136593503929312862425188075100009628294083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 163184082040997462567204640423555160609431361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G022082E0LogDown_exact : rdn (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK) = q11EdgeS004G022082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G022082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogArgument = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163184082040997462567204640423555160609431361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK) = N3.frac (163184082040997462567204640423555160609431361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1327014867181 : Int) * 135207826309531537419594366597782736100000000 ≤ (163184082040997462567204640423555160609431361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54737910759052128551424339764717976753083136 rfl
  have hInt18 : (163184082040997462567204640423555160609431361 : Int) * 1099511627776 < ((1327014867181 : Int)+1) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80469915550479408868170026833064759346916863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK)) = N3.frac (1327014867181) 1099511627776 := root129_rdn_cert (1327014867181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082E0LogDown = N3.frac (1327014867181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1327014867181 : Int) * 1099511627776 = (1327014867181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK)) = q11EdgeS004G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082E0LogUp_exact : rup (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK) = q11EdgeS004G022082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G022082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogArgument = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135207826309531537419594366597782736100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163184082040997462567204640423555160609431361 : Int) * 1 * (135207826309531537419594366597782736100000000 : Int) = (163184082040997462567204640423555160609431361 : Int) * 33801956577382884354898591649445684025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK) = N3.frac (163184082040997462567204640423555160609431361) (135207826309531537419594366597782736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (135207826309531537419594366597782736100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1327014867182 : Int)-1) * 135207826309531537419594366597782736100000000 < (163184082040997462567204640423555160609431361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54737910759052128551424339764717976753083135 rfl
  have hInt18 : (163184082040997462567204640423555160609431361 : Int) * 1099511627776 ≤ (1327014867182 : Int) * 135207826309531537419594366597782736100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80469915550479408868170026833064759346916864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK)) = N3.frac (1327014867182) 1099511627776 := root129_rup_cert (1327014867182 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082E0LogUp = N3.frac (663507433591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1327014867182 : Int) * 549755813888 = (663507433591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082E0LogArgument / pow2z q11EdgeS004G022082E0LogK)) = q11EdgeS004G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082E0LogY_exact : logCoordinate q11EdgeS004G022082E0LogDown = q11EdgeS004G022082E0LogY := by
  have hBridge1 : q11EdgeS004G022082E0LogDown = N3.frac (1327014867181) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1327014867181 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (227503239405 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082E0LogDown - (1 : Rat)) = N3.frac (227503239405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1327014867181 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2426526494957 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082E0LogDown + (1 : Rat)) = N3.frac (2426526494957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227503239405 : Int) * 1099511627776 * (2426526494957 : Int) = (227503239405 : Int) * 1099511627776 * (2426526494957 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082E0LogDown - (1 : Rat)) / (q11EdgeS004G022082E0LogDown + (1 : Rat))) = N3.frac (227503239405) (2426526494957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082E0LogDown = ((q11EdgeS004G022082E0LogDown - (1 : Rat)) / (q11EdgeS004G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082E0LogDown = N3.frac (227503239405) (2426526494957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt23 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227503239405 : Int) * 2426526494957 = (227503239405 : Int) * 2426526494957 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082E0LogDown = q11EdgeS004G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082E0LogH0 : Rat := ((546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148 : Rat) / 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173)
def q11EdgeS004G022082E0LogH1 : Rat := ((93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197 : Rat) / 277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831)
def q11EdgeS004G022082E0LogH2 : Rat := ((15817503412536708074755117259087255921278473640849541202824787002255865143648 : Rat) / 78590663558396416319650867806917451258350516458589535675393047488567371423865)
def q11EdgeS004G022082E0LogH3 : Rat := ((383984044480255800244632945056618093986393457779111 : Rat) / 2669505843897741981880508157233452539384938520027677)
def q11EdgeS004G022082E0LogH4 : Rat := ((65234158653469259913536564 : Rat) / 582915052242102070896753051)
def q11EdgeS004G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082E0LogP1 : Rat := ((51757723939768744754025 : Rat) / 5888030830728303746431849)
def q11EdgeS004G022082E0LogP2 : Rat := ((2678861987425310633238351786705790957753700625 : Rat) / 34668907063607038725720885158876007004999201558801)
def q11EdgeS004G022082E0LogP3 : Rat := ((138651799217899478236062082429493772337526011039263199628499113765625 : Rat) / 204131593658172509921171085212772600671040302489842949806215707762512653049)
def q11EdgeS004G022082E0LogP4 : Rat := ((7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625 : Rat) / 1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601)
def q11EdgeS004G022082E0LogP5 : Rat := ((371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625 : Rat) / 7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249)
def q11EdgeS004G022082E0LogP6 : Rat := ((19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625 : Rat) / 41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401)
theorem q11EdgeS004G022082E0LogH6_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 6 0 = q11EdgeS004G022082E0LogH6 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082E0LogH5_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 5 1 = q11EdgeS004G022082E0LogH5 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5888030830728303746431849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH6)) = q11EdgeS004G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 5 0 q11EdgeS004G022082E0LogH6 q11EdgeS004G022082E0LogH5 q11EdgeS004G022082E0LogH6_exact hBridge32
theorem q11EdgeS004G022082E0LogH4_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 4 2 = q11EdgeS004G022082E0LogH4 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH4 = N3.frac (65234158653469259913536564) (582915052242102070896753051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64768339138011341210750339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (1 : Int) * (64768339138011341210750339 : Int) = (51757723939768744754025 : Int) * 5888030830728303746431849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH5) = N3.frac (51757723939768744754025) (64768339138011341210750339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64768339138011341210750339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582915052242102070896753051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64768339138011341210750339 + (51757723939768744754025 : Int) * 9) * (582915052242102070896753051 : Int) = (65234158653469259913536564 : Int) * 9 * 64768339138011341210750339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH5)) = N3.frac (65234158653469259913536564) (582915052242102070896753051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582915052242102070896753051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582915052242102070896753051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65234158653469259913536564 : Int) * 582915052242102070896753051 = (65234158653469259913536564 : Int) * 582915052242102070896753051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH5)) = q11EdgeS004G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 4 1 q11EdgeS004G022082E0LogH5 q11EdgeS004G022082E0LogH4 q11EdgeS004G022082E0LogH5_exact hBridge32
theorem q11EdgeS004G022082E0LogH3_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 3 3 = q11EdgeS004G022082E0LogH3 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH3 = N3.frac (383984044480255800244632945056618093986393457779111) (2669505843897741981880508157233452539384938520027677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH4 = N3.frac (65234158653469259913536564) (582915052242102070896753051) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (582915052242102070896753051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381357977699677425982929736747636077054991217146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (65234158653469259913536564 : Int) * (381357977699677425982929736747636077054991217146811 : Int) = (375152397225482037386172615568859561628891518900 : Int) * 5888030830728303746431849 * 582915052242102070896753051 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH4) = N3.frac (375152397225482037386172615568859561628891518900) (381357977699677425982929736747636077054991217146811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381357977699677425982929736747636077054991217146811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2669505843897741981880508157233452539384938520027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381357977699677425982929736747636077054991217146811 + (375152397225482037386172615568859561628891518900 : Int) * 7) * (2669505843897741981880508157233452539384938520027677 : Int) = (383984044480255800244632945056618093986393457779111 : Int) * 7 * 381357977699677425982929736747636077054991217146811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH4)) = N3.frac (383984044480255800244632945056618093986393457779111) (2669505843897741981880508157233452539384938520027677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2669505843897741981880508157233452539384938520027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2669505843897741981880508157233452539384938520027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383984044480255800244632945056618093986393457779111 : Int) * 2669505843897741981880508157233452539384938520027677 = (383984044480255800244632945056618093986393457779111 : Int) * 2669505843897741981880508157233452539384938520027677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH4)) = q11EdgeS004G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 3 2 q11EdgeS004G022082E0LogH4 q11EdgeS004G022082E0LogH3 q11EdgeS004G022082E0LogH4_exact hBridge32
theorem q11EdgeS004G022082E0LogH2_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 2 4 = q11EdgeS004G022082E0LogH2 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH2 = N3.frac (15817503412536708074755117259087255921278473640849541202824787002255865143648) (78590663558396416319650867806917451258350516458589535675393047488567371423865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH3 = N3.frac (383984044480255800244632945056618093986393457779111) (2669505843897741981880508157233452539384938520027677) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2669505843897741981880508157233452539384938520027677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15718132711679283263930173561383490251670103291717907135078609497713474284773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (383984044480255800244632945056618093986393457779111 : Int) * (15718132711679283263930173561383490251670103291717907135078609497713474284773 : Int) = (19874140171484962164988739540753133921674069826326813549235500908478171775 : Int) * 5888030830728303746431849 * 2669505843897741981880508157233452539384938520027677 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH3) = N3.frac (19874140171484962164988739540753133921674069826326813549235500908478171775) (15718132711679283263930173561383490251670103291717907135078609497713474284773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15718132711679283263930173561383490251670103291717907135078609497713474284773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78590663558396416319650867806917451258350516458589535675393047488567371423865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15718132711679283263930173561383490251670103291717907135078609497713474284773 + (19874140171484962164988739540753133921674069826326813549235500908478171775 : Int) * 5) * (78590663558396416319650867806917451258350516458589535675393047488567371423865 : Int) = (15817503412536708074755117259087255921278473640849541202824787002255865143648 : Int) * 5 * 15718132711679283263930173561383490251670103291717907135078609497713474284773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH3)) = N3.frac (15817503412536708074755117259087255921278473640849541202824787002255865143648) (78590663558396416319650867806917451258350516458589535675393047488567371423865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78590663558396416319650867806917451258350516458589535675393047488567371423865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78590663558396416319650867806917451258350516458589535675393047488567371423865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15817503412536708074755117259087255921278473640849541202824787002255865143648 : Int) * 78590663558396416319650867806917451258350516458589535675393047488567371423865 = (15817503412536708074755117259087255921278473640849541202824787002255865143648 : Int) * 78590663558396416319650867806917451258350516458589535675393047488567371423865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH3)) = q11EdgeS004G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 2 3 q11EdgeS004G022082E0LogH3 q11EdgeS004G022082E0LogH2 q11EdgeS004G022082E0LogH3_exact hBridge32
theorem q11EdgeS004G022082E0LogH1_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 1 5 = q11EdgeS004G022082E0LogH1 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH1 = N3.frac (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197) (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH2 = N3.frac (15817503412536708074755117259087255921278473640849541202824787002255865143648) (78590663558396416319650867806917451258350516458589535675393047488567371423865) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78590663558396416319650867806917451258350516458589535675393047488567371423865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (15817503412536708074755117259087255921278473640849541202824787002255865143648 : Int) * (92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277 : Int) = (163735595008484998201433532774724677003204283879118846398634731878646816373553593111887850610236640 : Int) * 5888030830728303746431849 * 78590663558396416319650867806917451258350516458589535675393047488567371423865 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH2) = N3.frac (163735595008484998201433532774724677003204283879118846398634731878646816373553593111887850610236640) (92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277 + (163735595008484998201433532774724677003204283879118846398634731878646816373553593111887850610236640 : Int) * 3) * (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 : Int) = (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197 : Int) * 3 * 92548850007846695871152908741798326940268765586075238739678392174250716875188087740842912816062935277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH2)) = N3.frac (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197) (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197 : Int) * 277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 = (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197 : Int) * 277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH2)) = q11EdgeS004G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 1 4 q11EdgeS004G022082E0LogH2 q11EdgeS004G022082E0LogH1 q11EdgeS004G022082E0LogH2_exact hBridge32
theorem q11EdgeS004G022082E0LogH0_exact : hsum (q11EdgeS004G022082E0LogY ^ 2) 0 6 = q11EdgeS004G022082E0LogH0 := by
  have hBridge1 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt2 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge6 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge8 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E0LogH0 = N3.frac (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148) (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E0LogH1 = N3.frac (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197) (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831) := rfl
  have hInt19 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51757723939768744754025 : Int) * (93040056792872150865757209340122500971278378437712595278874296369886657324308748520178576367893645197 : Int) * (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) = (1605180524941960847668243340405220659467742861223743944563036927678922013250942689570627573388589617819250116389109462555975 : Int) * 5888030830728303746431849 * 277646550023540087613458726225394980820806296758225716219035176522752150625564263222528738448188805831 := rfl
  have hBridge23 : ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH1) = N3.frac (1605180524941960847668243340405220659467742861223743944563036927678922013250942689570627573388589617819250116389109462555975) (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 + (1605180524941960847668243340405220659467742861223743944563036927678922013250942689570627573388589617819250116389109462555975 : Int) * 1) * (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) = (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148 : Int) * 1 * 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH1)) = N3.frac (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148) (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148 : Int) * 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 = (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148 : Int) * 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082E0LogY ^ 2) * q11EdgeS004G022082E0LogH1)) = q11EdgeS004G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 0 5 q11EdgeS004G022082E0LogH1 q11EdgeS004G022082E0LogH0 q11EdgeS004G022082E0LogH1_exact hBridge32
theorem q11EdgeS004G022082E0LogP0_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082E0LogP0 := by
  have hBridge1 : q11EdgeS004G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082E0LogP1_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082E0LogP1 := by
  have hBridge1 : q11EdgeS004G022082E0LogP1 = N3.frac (51757723939768744754025) (5888030830728303746431849) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51757723939768744754025 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 1 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP0 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51757723939768744754025 : Int) * 5888030830728303746431849 = (51757723939768744754025 : Int) * 5888030830728303746431849 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP0 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 0 q11EdgeS004G022082E0LogP0 q11EdgeS004G022082E0LogP1 q11EdgeS004G022082E0LogP0_exact hBridge19
theorem q11EdgeS004G022082E0LogP2_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082E0LogP2 := by
  have hBridge1 : q11EdgeS004G022082E0LogP2 = N3.frac (2678861987425310633238351786705790957753700625) (34668907063607038725720885158876007004999201558801) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP1 = N3.frac (51757723939768744754025) (5888030830728303746431849) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34668907063607038725720885158876007004999201558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51757723939768744754025 : Int) * (51757723939768744754025 : Int) * (34668907063607038725720885158876007004999201558801 : Int) = (2678861987425310633238351786705790957753700625 : Int) * 5888030830728303746431849 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP1 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (2678861987425310633238351786705790957753700625) (34668907063607038725720885158876007004999201558801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34668907063607038725720885158876007004999201558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34668907063607038725720885158876007004999201558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2678861987425310633238351786705790957753700625 : Int) * 34668907063607038725720885158876007004999201558801 = (2678861987425310633238351786705790957753700625 : Int) * 34668907063607038725720885158876007004999201558801 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP1 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 1 q11EdgeS004G022082E0LogP1 q11EdgeS004G022082E0LogP2 q11EdgeS004G022082E0LogP1_exact hBridge19
theorem q11EdgeS004G022082E0LogP3_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082E0LogP3 := by
  have hBridge1 : q11EdgeS004G022082E0LogP3 = N3.frac (138651799217899478236062082429493772337526011039263199628499113765625) (204131593658172509921171085212772600671040302489842949806215707762512653049) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP2 = N3.frac (2678861987425310633238351786705790957753700625) (34668907063607038725720885158876007004999201558801) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (34668907063607038725720885158876007004999201558801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204131593658172509921171085212772600671040302489842949806215707762512653049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2678861987425310633238351786705790957753700625 : Int) * (51757723939768744754025 : Int) * (204131593658172509921171085212772600671040302489842949806215707762512653049 : Int) = (138651799217899478236062082429493772337526011039263199628499113765625 : Int) * 34668907063607038725720885158876007004999201558801 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP2 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (138651799217899478236062082429493772337526011039263199628499113765625) (204131593658172509921171085212772600671040302489842949806215707762512653049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204131593658172509921171085212772600671040302489842949806215707762512653049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204131593658172509921171085212772600671040302489842949806215707762512653049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138651799217899478236062082429493772337526011039263199628499113765625 : Int) * 204131593658172509921171085212772600671040302489842949806215707762512653049 = (138651799217899478236062082429493772337526011039263199628499113765625 : Int) * 204131593658172509921171085212772600671040302489842949806215707762512653049 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP2 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 2 q11EdgeS004G022082E0LogP2 q11EdgeS004G022082E0LogP3 q11EdgeS004G022082E0LogP2_exact hBridge19
theorem q11EdgeS004G022082E0LogP4_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082E0LogP4 := by
  have hBridge1 : q11EdgeS004G022082E0LogP4 = N3.frac (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625) (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP3 = N3.frac (138651799217899478236062082429493772337526011039263199628499113765625) (204131593658172509921171085212772600671040302489842949806215707762512653049) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (204131593658172509921171085212772600671040302489842949806215707762512653049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138651799217899478236062082429493772337526011039263199628499113765625 : Int) * (51757723939768744754025 : Int) * (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 : Int) = (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625 : Int) * 204131593658172509921171085212772600671040302489842949806215707762512653049 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP3 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625) (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625 : Int) * 1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 = (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625 : Int) * 1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP3 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 3 q11EdgeS004G022082E0LogP3 q11EdgeS004G022082E0LogP4 q11EdgeS004G022082E0LogP3_exact hBridge19
theorem q11EdgeS004G022082E0LogP5_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082E0LogP5 := by
  have hBridge1 : q11EdgeS004G022082E0LogP5 = N3.frac (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625) (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP4 = N3.frac (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625) (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7176301547672285145279127758624958486607276474022931958967122310203018520388560882125390625 : Int) * (51757723939768744754025 : Int) * (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 : Int) = (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625 : Int) * 1201933116985022024300687126516861388834659293325652451164654443821437881495949191439518348260557601 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP4 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625) (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625 : Int) * 7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 = (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625 : Int) * 7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP4 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 4 q11EdgeS004G022082E0LogP4 q11EdgeS004G022082E0LogP5 q11EdgeS004G022082E0LogP4_exact hBridge19
theorem q11EdgeS004G022082E0LogP6_exact : (q11EdgeS004G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082E0LogP6 := by
  have hBridge1 : q11EdgeS004G022082E0LogP6 = N3.frac (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625) (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401) := rfl
  have hBridge2 : q11EdgeS004G022082E0LogP5 = N3.frac (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625) (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249) := rfl
  have hBridge3 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hInt4 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge8 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge10 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge9.trans hBridge8
  have hInt11 : (7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371429034412957326758722161284939692043925337735140964097398720239741247456194486370808911234041892310222666015625 : Int) * (51757723939768744754025 : Int) * (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 : Int) = (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625 : Int) * 7077019249281178719372156371942948613083525208197679874192199030757818840791739980419104122546056535526700074035046885434249 * 5888030830728303746431849 := rfl
  have hBridge15 : (q11EdgeS004G022082E0LogP5 * (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625) (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625 : Int) * 41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 = (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625 : Int) * 41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 := rfl
  have hBridge19 : (q11EdgeS004G022082E0LogP5 * (q11EdgeS004G022082E0LogY ^ 2)) = q11EdgeS004G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0LogY ^ 2) 5 q11EdgeS004G022082E0LogP5 q11EdgeS004G022082E0LogP6 q11EdgeS004G022082E0LogP5_exact hBridge19
def q11EdgeS004G022082E0LogPositive : QI := ⟨((1731027361095 : Rat) / 1099511627776), ((1731027361097 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082E0LogPositive_exact : logPos q11EdgeS004G022082E0LogArgument q11EdgeS004G022082E0LogK = q11EdgeS004G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082E0LogArgument q11EdgeS004G022082E0LogK q11EdgeS004G022082E0LogDown q11EdgeS004G022082E0LogUp q11EdgeS004G022082E0LogY q11EdgeS004G022082E0LogH0 q11EdgeS004G022082E0LogP6 q11EdgeS004G022082E0LogPositive
    q11EdgeS004G022082E0LogDown_exact q11EdgeS004G022082E0LogUp_exact q11EdgeS004G022082E0LogY_exact q11EdgeS004G022082E0LogH0_exact q11EdgeS004G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0LogDown = N3.frac (1327014867181) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082E0LogUp = N3.frac (663507433591) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082E0LogY = N3.frac (227503239405) (2426526494957) := rfl
  have hBridge7 : q11EdgeS004G022082E0LogH0 = N3.frac (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148) (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173) := rfl
  have hBridge8 : q11EdgeS004G022082E0LogP6 = N3.frac (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625) (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1327014867181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1327014867180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2426526494957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2426526494956 rfl
  have hInt15 : (0 : Int) * 2426526494957 ≤ (227503239405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227503239405 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227503239405 : Int) * (546535662719592722239324283980012263866899183892445094257362362296030972754214921181841645009434942853375155817087719640993148 : Int) * (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) = (124338633719065836471708660283734936301347196088082056049650500193270279875797189436455725303380501287743901886134085871370384801408596940 : Int) * 2426526494957 * 544930482194650761391656040639607043207431441031221350312799325368352050740963978492271017436046353235555905700698610178437173 := rfl
  have hBridge21 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0) = N3.frac (124338633719065836471708660283734936301347196088082056049650500193270279875797189436455725303380501287743901886134085871370384801408596940) (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (124338633719065836471708660283734936301347196088082056049650500193270279875797189436455725303380501287743901886134085871370384801408596940 : Int) * (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) = (248677267438131672943417320567469872602694392176164112099301000386540559751594378872911450606761002575487803772268171742740769602817193880 : Int) * 1 * 1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) = N3.frac (248677267438131672943417320567469872602694392176164112099301000386540559751594378872911450606761002575487803772268171742740769602817193880) (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (101112649357259576614000512203509567357466090140796862778545511916394999113721675036660743550224770476925911952690224441344279154943409827707049237971726237649757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227503239405 : Int) * (19224321426360710364662891424619297517473469633920032152256139261224175517962249895379584503160384792760563288967883472926036367431640625 : Int) * (101112649357259576614000512203509567357466090140796862778545511916394999113721675036660743550224770476925911952690224441344279154943409827707049237971726237649757 : Int) = (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 2426526494957 * 41669707529425255271224968915978080437507502921211534269341496677116102732205142253823016536705551277322546052650908277681207932116027345824648996401 := rfl
  have hBridge31 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) = N3.frac (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125) (101112649357259576614000512203509567357466090140796862778545511916394999113721675036660743550224770476925911952690224441344279154943409827707049237971726237649757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2426526494957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (227503239405 : Int) * (227503239405 : Int) * (5888030830728303746431849 : Int) = (51757723939768744754025 : Int) * 2426526494957 * 2426526494957 := rfl
  have hBridge36 : (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) = N3.frac (51757723939768744754025) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082E0LogY ^ 2) = (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogY) := pow_two q11EdgeS004G022082E0LogY
  have hBridge38 : (q11EdgeS004G022082E0LogY ^ 2) = N3.frac (51757723939768744754025) (5888030830728303746431849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5888030830728303746431849 - (51757723939768744754025 : Int) * 1) * (5888030830728303746431849 : Int) = (5836273106788535001677824 : Int) * 1 * 5888030830728303746431849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2)) = N3.frac (5836273106788535001677824) (5888030830728303746431849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (101112649357259576614000512203509567357466090140796862778545511916394999113721675036660743550224770476925911952690224441344279154943409827707049237971726237649757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5888030830728303746431849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (100223835975892762226042864438978428742915647954835404714248209989360848664979395451526129286736342543715207493770925681850125921294137079453531730192803857170432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5836273106788535001677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 5888030830728303746431849 * (100223835975892762226042864438978428742915647954835404714248209989360848664979395451526129286736342543715207493770925681850125921294137079453531730192803857170432 : Int) = (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 101112649357259576614000512203509567357466090140796862778545511916394999113721675036660743550224770476925911952690224441344279154943409827707049237971726237649757 * (5836273106788535001677824 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))) = N3.frac (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125) (100223835975892762226042864438978428742915647954835404714248209989360848664979395451526129286736342543715207493770925681850125921294137079453531730192803857170432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (100223835975892762226042864438978428742915647954835404714248209989360848664979395451526129286736342543715207493770925681850125921294137079453531730192803857170432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * (50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 : Int) = (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 1 * 100223835975892762226042864438978428742915647954835404714248209989360848664979395451526129286736342543715207493770925681850125921294137079453531730192803857170432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2)))) = N3.frac (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125) (50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G022082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G022082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((663507433591 : Int) * 1099511627776 - (1327014867181 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1327014867181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1327014867181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1327014867181 : Int) = (1 : Int) * 1099511627776 * (1327014867181 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) / q11EdgeS004G022082E0LogDown) = N3.frac (1) (1327014867181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((248677267438131672943417320567469872602694392176164112099301000386540559751594378872911450606761002575487803772268171742740769602817193880 : Int) * 50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 - (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561) * (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) = (725674224109077298745719886118394956386046900537996054828116805551513759416242835631918870050039494179715098202849575311324418998753741024198837781801217742492935 : Int) * 1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 * 50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) = N3.frac (725674224109077298745719886118394956386046900537996054828116805551513759416242835631918870050039494179715098202849575311324418998753741024198837781801217742492935) (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((725674224109077298745719886118394956386046900537996054828116805551513759416242835631918870050039494179715098202849575311324418998753741024198837781801217742492935 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) * (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Int) = (2896716195412492030676779142708197681066735713348273974653000691739497367222309426004036215351951036397290525562429559694815393706902877148036598654730338385188756968017742045619 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogK : Rat) * L2.lo)) = N3.frac (2896716195412492030676779142708197681066735713348273974653000691739497367222309426004036215351951036397290525562429559694815393706902877148036598654730338385188756968017742045619) (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((248677267438131672943417320567469872602694392176164112099301000386540559751594378872911450606761002575487803772268171742740769602817193880 : Int) * 50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 + (4373595399860011767977766639894685554100688932861706783360025861227303436236705615700977816571925000619327740772714589097234887557537082081298828125 : Int) * 1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561) * (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) = (725674224109750832437298327930663532448590682113327560923777508396151203398871840361099322714857444763467174652944951783403417045474715196882698492441737762024185 : Int) * 1322288252955013809054406471798962026983939069700369176779341582560981514619694337470244325454005790424455388047337813662524437739725836561 * 50111917987946381113021432219489214371457823977417702357124104994680424332489697725763064643368171271857603746885462840925062960647068539726765865096401928585216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) = N3.frac (725674224109750832437298327930663532448590682113327560923777508396151203398871840361099322714857444763467174652944951783403417045474715196882698492441737762024185) (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1327014867181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((725674224109750832437298327930663532448590682113327560923777508396151203398871840361099322714857444763467174652944951783403417045474715196882698492441737762024185 : Int) * 1327014867181 + (1 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) * (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) = (725674224112658575056089628881251469462897133667960207488446820464448785328094137720946814840016401179955896686643596698743861312761593630619868733996034649860857 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 * 1327014867181 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) / q11EdgeS004G022082E0LogDown)) = N3.frac (725674224112658575056089628881251469462897133667960207488446820464448785328094137720946814840016401179955896686643596698743861312761593630619868733996034649860857) (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((725674224112658575056089628881251469462897133667960207488446820464448785328094137720946814840016401179955896686643596698743861312761593630619868733996034649860857 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632) * (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Int) = (2896716195414199716299035888110057086473809465604555584986221421474613063211369071779930728547551698843316521979891298168366911809085367441502923769998313936071975706204027969101 : Int) * 3858617685071871345702650280900669506602252446261163081498556084590392673601706724883755977539349187933035488510180638751229847969824277558960971612422948501061632 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) / q11EdgeS004G022082E0LogDown)) + ((q11EdgeS004G022082E0LogK : Rat) * L2.hi)) = N3.frac (2896716195414199716299035888110057086473809465604555584986221421474613063211369071779930728547551698843316521979891298168366911809085367441502923769998313936071975706204027969101) (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1731027361095 : Int) * 1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 ≤ (2896716195412492030676779142708197681066735713348273974653000691739497367222309426004036215351951036397290525562429559694815393706902877148036598654730338385188756968017742045619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1680431775741211299605705109500036480265821859032014265379226725306904133747575917194901602375389833228427714122745771621059099052913485399952740691781643399249928626622739513344 rfl
  have hInt114 : (2896716195412492030676779142708197681066735713348273974653000691739497367222309426004036215351951036397290525562429559694815393706902877148036598654730338385188756968017742045619 : Int) * 1099511627776 < ((1731027361095 : Int)+1) * 1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159500515800780575901006030608391285867606927370288992323865890102180507519107053273503156811998199652849126330488251831332452904133155739535942823968740216750071373377260486655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogK : Rat) * L2.lo))) = N3.frac (1731027361095) 1099511627776 := root129_rdn_cert (1731027361095 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1731027361097 : Int)-1) * 1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 < (2896716195414199716299035888110057086473809465604555584986221421474613063211369071779930728547551698843316521979891298168366911809085367441502923769998313936071975706204027969101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1718119682456405015493432065618765962320739171163777327439758314515944907088631652888492691281958863722851372922946940495267747870345909189586685571809409088717934274071941349375 rfl
  have hInt118 : (2896716195414199716299035888110057086473809465604555584986221421474613063211369071779930728547551698843316521979891298168366911809085367441502923769998313936071975706204027969101 : Int) * 1099511627776 ≤ (1731027361097 : Int) * 1839932291541991875506711140108427766133428786402303257703092615409084641266682970468404759187388032881276840453234023452391551957046641139488683515750383616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121812609085586860013279074489661803812689615238525930263334300893139734178051317579912067905429169158425467530287082957123804086700731949901997943940974527282065725928058650624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) / q11EdgeS004G022082E0LogDown)) + ((q11EdgeS004G022082E0LogK : Rat) * L2.hi))) = N3.frac (1731027361097) 1099511627776 := root129_rup_cert (1731027361097 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082E0LogPositive.lo = N3.frac (1731027361095) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082E0LogPositive.hi = N3.frac (1731027361097) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1731027361095 : Int) * 1099511627776 = (1731027361095 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogK : Rat) * L2.lo))) = q11EdgeS004G022082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1731027361097 : Int) * 1099511627776 = (1731027361097 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E0LogY * q11EdgeS004G022082E0LogP6) / ((1 : Rat) - (q11EdgeS004G022082E0LogY ^ 2))))) + ((q11EdgeS004G022082E0LogUp - q11EdgeS004G022082E0LogDown) / q11EdgeS004G022082E0LogDown)) + ((q11EdgeS004G022082E0LogK : Rat) * L2.hi))) = q11EdgeS004G022082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082E0LogValue : QI := ⟨((1731027361095 : Rat) / 1099511627776), ((1731027361097 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082E0LogValue_exact : logI q11EdgeS004G022082E0LogArgument = q11EdgeS004G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082E0LogArgument q11EdgeS004G022082E0LogK q11EdgeS004G022082E0LogPositive q11EdgeS004G022082E0LogValue q11EdgeS004G022082E0LogK_exact q11EdgeS004G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0LogArgument = N3.frac (163184082040997462567204640423555160609431361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (163184082040997462567204640423555160609431361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163184082040997462567204640423555160609431360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082E0LogPositive.lo = N3.frac (1731027361095) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082E0LogPositive.hi = N3.frac (1731027361097) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082E0LogValue.lo = N3.frac (1731027361095) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082E0LogValue.hi = N3.frac (1731027361097) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1731027361095 : Int) * 1099511627776 = (1731027361095 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082E0LogPositive.lo = q11EdgeS004G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1731027361097 : Int) * 1099511627776 = (1731027361097 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082E0LogPositive.hi = q11EdgeS004G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082E0AtanMagnitude : Rat := ((11909745459522814180769 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082E0AtanReduced : Rat := ((4619745136950000000000 : Rat) / 11909745459522814180769)
def q11EdgeS004G022082E0AtanRatio : Rat := ((-2670255185622814180769 : Rat) / 28439236055995628361538)
def q11EdgeS004G022082E0AtanDown : Rat := ((-103236831677 : Rat) / 1099511627776)
def q11EdgeS004G022082E0AtanUp : Rat := ((-25809207919 : Rat) / 274877906944)
def q11EdgeS004G022082E0AtanIndex : Nat := 2
theorem q11EdgeS004G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082E0AtanArgument = q11EdgeS004G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082E0AtanArgument = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (11909745459522814180769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11909745459522814180769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082E0AtanMagnitude = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11909745459522814180769 : Int) * 4619745136950000000000 = (11909745459522814180769 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082E0AtanArgument = q11EdgeS004G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082E0AtanMagnitude = q11EdgeS004G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G022082E0AtanMagnitude = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (11909745459522814180769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7290000322572814180768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (11909745459522814180769 : Int) = (4619745136950000000000 : Int) * 1 * (11909745459522814180769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082E0AtanMagnitude) = N3.frac (4619745136950000000000) (11909745459522814180769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082E0AtanReduced = N3.frac (4619745136950000000000) (11909745459522814180769) := rfl
  have hInt14 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 11909745459522814180769 = (4619745136950000000000 : Int) * 11909745459522814180769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082E0AtanMagnitude) = q11EdgeS004G022082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082E0AtanIndex_exact : atIdx q11EdgeS004G022082E0AtanReduced = q11EdgeS004G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G022082E0AtanReduced = N3.frac (4619745136950000000000) (11909745459522814180769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11909745459522814180769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11909745459522814180768 rfl
  have hInt12 : (1 : Int) * 11909745459522814180769 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25048215636077185819231 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11909745459522814180769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11909745459522814180768 rfl
  have hInt24 : (3 : Int) * 11909745459522814180769 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228724717031557457693 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11909745459522814180769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11909745459522814180768 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4619745136950000000000 : Int) * 8 < (5 : Int) * 11909745459522814180769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22590766202014070903844 rfl
  have hBridge37 : q11EdgeS004G022082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082E0AtanIndex]
theorem q11EdgeS004G022082E0AtanRatio_exact : (q11EdgeS004G022082E0AtanReduced - (q11EdgeS004G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082E0AtanReduced * ((q11EdgeS004G022082E0AtanIndex : Rat) / 4)) = q11EdgeS004G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G022082E0AtanReduced = N3.frac (4619745136950000000000) (11909745459522814180769) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23819490919045628361538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 2 - (1 : Int) * 11909745459522814180769) * (23819490919045628361538 : Int) = (-2670255185622814180769 : Int) * 11909745459522814180769 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082E0AtanReduced - ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2670255185622814180769) (23819490919045628361538) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (1 : Int) * (11909745459522814180769 : Int) = (2309872568475000000000 : Int) * 11909745459522814180769 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082E0AtanReduced * ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2309872568475000000000) (11909745459522814180769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11909745459522814180769 + (2309872568475000000000 : Int) * 1) * (11909745459522814180769 : Int) = (14219618027997814180769 : Int) * 1 * 11909745459522814180769 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082E0AtanReduced * ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14219618027997814180769) (11909745459522814180769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23819490919045628361538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11909745459522814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28439236055995628361538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14219618027997814180769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2670255185622814180769 : Int) * 11909745459522814180769 * (28439236055995628361538 : Int) = (-2670255185622814180769 : Int) * 23819490919045628361538 * (14219618027997814180769 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082E0AtanReduced - ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082E0AtanReduced * ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2670255185622814180769) (28439236055995628361538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082E0AtanRatio = N3.frac (-2670255185622814180769) (28439236055995628361538) := rfl
  have hInt35 : (28439236055995628361538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28439236055995628361538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2670255185622814180769 : Int) * 28439236055995628361538 = (-2670255185622814180769 : Int) * 28439236055995628361538 := rfl
  have hBridge38 : ((q11EdgeS004G022082E0AtanReduced - ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082E0AtanReduced * ((q11EdgeS004G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082E0AtanDown_exact : rdn q11EdgeS004G022082E0AtanRatio = q11EdgeS004G022082E0AtanDown := by
  have hBridge1 : q11EdgeS004G022082E0AtanRatio = N3.frac (-2670255185622814180769) (28439236055995628361538) := rfl
  have hInt2 : 0 < (28439236055995628361538 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103236831677 : Int) * 28439236055995628361538 ≤ (-2670255185622814180769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13844579548646701399482 rfl
  have hInt4 : (-2670255185622814180769 : Int) * 1099511627776 < ((-103236831677 : Int)+1) * 28439236055995628361538 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14594656507348926962055 rfl
  have hBridge5 : (rdn q11EdgeS004G022082E0AtanRatio) = N3.frac (-103236831677) 1099511627776 := root129_rdn_cert (-103236831677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103236831677 : Int) * 1099511627776 = (-103236831677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082E0AtanRatio) = q11EdgeS004G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082E0AtanUp_exact : rup q11EdgeS004G022082E0AtanRatio = q11EdgeS004G022082E0AtanUp := by
  have hBridge1 : q11EdgeS004G022082E0AtanRatio = N3.frac (-2670255185622814180769) (28439236055995628361538) := rfl
  have hInt2 : 0 < (28439236055995628361538 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103236831676 : Int)-1) * 28439236055995628361538 < (-2670255185622814180769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13844579548646701399481 rfl
  have hInt4 : (-2670255185622814180769 : Int) * 1099511627776 ≤ (-103236831676 : Int) * 28439236055995628361538 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14594656507348926962056 rfl
  have hBridge5 : (rup q11EdgeS004G022082E0AtanRatio) = N3.frac (-103236831676) 1099511627776 := root129_rup_cert (-103236831676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082E0AtanUp = N3.frac (-25809207919) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103236831676 : Int) * 274877906944 = (-25809207919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082E0AtanRatio) = q11EdgeS004G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082E0AtanH0 : Rat := ((1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G022082E0AtanH1 : Rat := ((350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G022082E0AtanH2 : Rat := ((173823879682115149568000111628163468639335708531935450382253104977351156059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G022082E0AtanH3 : Rat := ((143703708501633877338390380961797936839770519081199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G022082E0AtanH4 : Rat := ((13202263425028573846076975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082E0AtanP1 : Rat := ((10657843414705230632329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G022082E0AtanP2 : Rat := ((113589626252375650696734726507187161179964241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G022082E0AtanP3 : Rat := ((1210620450132710214580136374889016970037474833939455397446038547289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G022082E0AtanP4 : Rat := ((12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G022082E0AtanP5 : Rat := ((137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G022082E0AtanP6 : Rat := ((1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G022082E0AtanH6_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 6 0 = q11EdgeS004G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082E0AtanH5_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 5 1 = q11EdgeS004G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10657843414705230632329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH6)) = q11EdgeS004G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 5 0 q11EdgeS004G022082E0AtanH6 q11EdgeS004G022082E0AtanH5 q11EdgeS004G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_12021013606c3e97 : q11EdgeS004G022082E0AtanH4 = N3.frac (13202263425028573846076975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanH4_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 4 2 = q11EdgeS004G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH4 = N3.frac (13202263425028573846076975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12021013606c3e97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10657843414705230632329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10657843414705230632329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH5) = N3.frac (-10657843414705230632329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10657843414705230632329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13202263425028573846076975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH5)) = N3.frac (13202263425028573846076975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13202263425028573846076975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13202263425028573846076975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH5)) = q11EdgeS004G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 4 1 q11EdgeS004G022082E0AtanH5 q11EdgeS004G022082E0AtanH4 q11EdgeS004G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_062c7b96f76cb962 : q11EdgeS004G022082E0AtanH3 = N3.frac (143703708501633877338390380961797936839770519081199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanH3_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 3 3 = q11EdgeS004G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH3 = N3.frac (143703708501633877338390380961797936839770519081199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_062c7b96f76cb962
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH4 = N3.frac (13202263425028573846076975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12021013606c3e97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10657843414705230632329 : Int) * (13202263425028573846076975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-140707656303644509110631068159154586595257524775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH4) = N3.frac (-140707656303644509110631068159154586595257524775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-140707656303644509110631068159154586595257524775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143703708501633877338390380961797936839770519081199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH4)) = N3.frac (143703708501633877338390380961797936839770519081199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143703708501633877338390380961797936839770519081199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143703708501633877338390380961797936839770519081199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH4)) = q11EdgeS004G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 3 2 q11EdgeS004G022082E0AtanH4 q11EdgeS004G022082E0AtanH3 q11EdgeS004G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c72651cd198898b : q11EdgeS004G022082E0AtanH2 = N3.frac (173823879682115149568000111628163468639335708531935450382253104977351156059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanH2_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 2 4 = q11EdgeS004G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH2 = N3.frac (173823879682115149568000111628163468639335708531935450382253104977351156059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c72651cd198898b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH3 = N3.frac (143703708501633877338390380961797936839770519081199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_062c7b96f76cb962
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10657843414705230632329 : Int) * (143703708501633877338390380961797936839770519081199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-218795946188979812149268189077092885517039451750165294357181790123640353 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH3) = N3.frac (-218795946188979812149268189077092885517039451750165294357181790123640353) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-218795946188979812149268189077092885517039451750165294357181790123640353 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173823879682115149568000111628163468639335708531935450382253104977351156059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH3)) = N3.frac (173823879682115149568000111628163468639335708531935450382253104977351156059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173823879682115149568000111628163468639335708531935450382253104977351156059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173823879682115149568000111628163468639335708531935450382253104977351156059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH3)) = q11EdgeS004G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 2 3 q11EdgeS004G022082E0AtanH3 q11EdgeS004G022082E0AtanH2 q11EdgeS004G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_92d15a4fed229bc3 : q11EdgeS004G022082E0AtanH1 = N3.frac (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanH1_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 1 5 = q11EdgeS004G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH1 = N3.frac (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92d15a4fed229bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH2 = N3.frac (173823879682115149568000111628163468639335708531935450382253104977351156059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c72651cd198898b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10657843414705230632329 : Int) * (173823879682115149568000111628163468639335708531935450382253104977351156059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1852587691388545284995033017309517971060611931225608531500106115327200399751600318436967729631411 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH2) = N3.frac (-1852587691388545284995033017309517971060611931225608531500106115327200399751600318436967729631411) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1852587691388545284995033017309517971060611931225608531500106115327200399751600318436967729631411 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH2)) = N3.frac (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH2)) = q11EdgeS004G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 1 4 q11EdgeS004G022082E0AtanH2 q11EdgeS004G022082E0AtanH1 q11EdgeS004G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ec015c0307a2b44 : q11EdgeS004G022082E0AtanH0 = N3.frac (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanH0_exact : hsum (-q11EdgeS004G022082E0AtanDown ^ 2) 0 6 = q11EdgeS004G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge8 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (-10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E0AtanH0 = N3.frac (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ec015c0307a2b44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E0AtanH1 = N3.frac (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92d15a4fed229bc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10657843414705230632329 : Int) * (350585273235561618310183548500666580938385634257622098509761759175339054354054090435351776614903629 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3736482945646264338227521901369312182633249404617986620939076136755904625666711190831252792010741940900031447405066821941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH1) = N3.frac (-3736482945646264338227521901369312182633249404617986620939076136755904625666711190831252792010741940900031447405066821941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3736482945646264338227521901369312182633249404617986620939076136755904625666711190831252792010741940900031447405066821941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH1)) = N3.frac (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082E0AtanDown ^ 2)) * q11EdgeS004G022082E0AtanH1)) = q11EdgeS004G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E0AtanDown ^ 2) 0 5 q11EdgeS004G022082E0AtanH1 q11EdgeS004G022082E0AtanH0 q11EdgeS004G022082E0AtanH1_exact hBridge33
theorem q11EdgeS004G022082E0AtanP0_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bab41452cd648589 : q11EdgeS004G022082E0AtanP1 = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP1_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP1 = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bab41452cd648589
  have hBridge2 : q11EdgeS004G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP0 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10657843414705230632329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10657843414705230632329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP0 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 0 q11EdgeS004G022082E0AtanP0 q11EdgeS004G022082E0AtanP1 q11EdgeS004G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21b584433632a3a1 : q11EdgeS004G022082E0AtanP2 = N3.frac (113589626252375650696734726507187161179964241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP2_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP2 = N3.frac (113589626252375650696734726507187161179964241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b584433632a3a1
  have hBridge2 : q11EdgeS004G022082E0AtanP1 = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bab41452cd648589
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10657843414705230632329 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (113589626252375650696734726507187161179964241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP1 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (113589626252375650696734726507187161179964241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113589626252375650696734726507187161179964241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (113589626252375650696734726507187161179964241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP1 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 1 q11EdgeS004G022082E0AtanP1 q11EdgeS004G022082E0AtanP2 q11EdgeS004G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1cf7fbd13baff71 : q11EdgeS004G022082E0AtanP3 = N3.frac (1210620450132710214580136374889016970037474833939455397446038547289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP3_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP3 = N3.frac (1210620450132710214580136374889016970037474833939455397446038547289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1cf7fbd13baff71
  have hBridge2 : q11EdgeS004G022082E0AtanP2 = N3.frac (113589626252375650696734726507187161179964241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b584433632a3a1
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113589626252375650696734726507187161179964241 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1210620450132710214580136374889016970037474833939455397446038547289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP2 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (1210620450132710214580136374889016970037474833939455397446038547289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1210620450132710214580136374889016970037474833939455397446038547289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1210620450132710214580136374889016970037474833939455397446038547289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP2 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 2 q11EdgeS004G022082E0AtanP2 q11EdgeS004G022082E0AtanP3 q11EdgeS004G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79c060f900bfc684 : q11EdgeS004G022082E0AtanP4 = N3.frac (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP4_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP4 = N3.frac (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79c060f900bfc684
  have hBridge2 : q11EdgeS004G022082E0AtanP3 = N3.frac (1210620450132710214580136374889016970037474833939455397446038547289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1cf7fbd13baff71
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1210620450132710214580136374889016970037474833939455397446038547289 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP3 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP3 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 3 q11EdgeS004G022082E0AtanP3 q11EdgeS004G022082E0AtanP4 q11EdgeS004G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe380746bda97b95 : q11EdgeS004G022082E0AtanP5 = N3.frac (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP5_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP5 = N3.frac (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe380746bda97b95
  have hBridge2 : q11EdgeS004G022082E0AtanP4 = N3.frac (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79c060f900bfc684
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12902603192154387611990943074927611345954171727069108406382560751656957981006730038706081 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP4 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP4 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 4 q11EdgeS004G022082E0AtanP4 q11EdgeS004G022082E0AtanP5 q11EdgeS004G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8da4b1a4aad8d3df : q11EdgeS004G022082E0AtanP6 = N3.frac (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanP6_exact : (q11EdgeS004G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G022082E0AtanP6 = N3.frac (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8da4b1a4aad8d3df
  have hBridge2 : q11EdgeS004G022082E0AtanP5 = N3.frac (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe380746bda97b95
  have hBridge3 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103236831677 : Int) * (-103236831677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10657843414705230632329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E0AtanDown ^ 2) = (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanDown) := pow_two q11EdgeS004G022082E0AtanDown
  have hBridge10 : (q11EdgeS004G022082E0AtanDown ^ 2) = N3.frac (10657843414705230632329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137513924464057327489554072746162288197581587662577317854752811998817422023516608844137529864801822148607492649 : Int) * (10657843414705230632329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E0AtanP5 * (q11EdgeS004G022082E0AtanDown ^ 2)) = N3.frac (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E0AtanP5 * (q11EdgeS004G022082E0AtanDown ^ 2)) = q11EdgeS004G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E0AtanDown ^ 2) 5 q11EdgeS004G022082E0AtanP5 q11EdgeS004G022082E0AtanP6 q11EdgeS004G022082E0AtanP5_exact hBridge19
def q11EdgeS004G022082E0AtanSeries : QI := ⟨((-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619 : Rat) / (6435 * 2 ^ 520)), ((-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G022082E0AtanShifted : QI := ⟨((779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709 : Rat) / (613689422607421875 * 2 ^ 520)), ((155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G022082E0AtanPositive : QI := ⟨((505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G022082E0AtanValue : QI := ⟨((1320257937959 : Rat) / 1099511627776), ((1320257937961 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_03b909b9bbd02cc5 : q11EdgeS004G022082E0AtanSeries.lo = N3.frac (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f11b65de7c138b73 : q11EdgeS004G022082E0AtanSeries.hi = N3.frac (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanSeries_exact : atser q11EdgeS004G022082E0AtanRatio = q11EdgeS004G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082E0AtanRatio q11EdgeS004G022082E0AtanDown q11EdgeS004G022082E0AtanUp q11EdgeS004G022082E0AtanH0 q11EdgeS004G022082E0AtanP6 q11EdgeS004G022082E0AtanSeries
    q11EdgeS004G022082E0AtanDown_exact q11EdgeS004G022082E0AtanUp_exact q11EdgeS004G022082E0AtanH0_exact q11EdgeS004G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0AtanDown = N3.frac (-103236831677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082E0AtanUp = N3.frac (-25809207919) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G022082E0AtanH0 = N3.frac (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ec015c0307a2b44
  have hBridge7 : q11EdgeS004G022082E0AtanP6 = N3.frac (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8da4b1a4aad8d3df
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-103236831677 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103236831676 rfl
  have hBridge11 : q11EdgeS004G022082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-103236831677 : Int) * (1274477206707373487541452468240121565610571118045847652230237305350864668272669680150843197081657484619872038679104942399179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-131572988865022252128089385023801618486956242245536871242078642342273267184872042109154027106739611363868945986393590355482822965993183 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) = N3.frac (-131572988865022252128089385023801618486956242245536871242078642342273267184872042109154027106739611363868945986393590355482822965993183) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082E0AtanDown) = N3.frac (103236831677) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-103236831677) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (103236831677 : Int) * (1465601874279525899406814519512926689906778150810897318119909012920136584485711911622971593943191274592930005714331923133681489249521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) = N3.frac (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat)) = N3.frac (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-131572988865022252128089385023801618486956242245536871242078642342273267184872042109154027106739611363868945986393590355482822965993183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) - (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat))) = N3.frac (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-131572988865022252128089385023801618486956242245536871242078642342273267184872042109154027106739611363868945986393590355482822965993183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (151304094000491130924423344697715644711546830776645927488075768869391358816401130231734618330465630315365401694173132895059578274983484529876717 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2067805784236240658643279788850659162885659651113791876280242237561039787024560624947148514905887134967635170824674698759914750168595379173199040095960283001789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) + (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat))) = N3.frac (-2067805784236240658643279788850659162885659651113791876280242237561039787024560624947148514905887134967635170824674698759914750168595379173199040095960283001789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25809207919 : Int) * 1099511627776 - (-103236831677 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G022082E0AtanUp - q11EdgeS004G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2067805784236240658643279788850659162885659651113791876280242237561039787024560624947148514905887134967635170824674698759914750168595379173199040095960283001789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) + (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G022082E0AtanUp - q11EdgeS004G022082E0AtanDown)) = N3.frac (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082E0AtanSeries.lo = N3.frac (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b909b9bbd02cc5
  have hBridge53 : q11EdgeS004G022082E0AtanSeries.hi = N3.frac (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11b65de7c138b73
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) - (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat))) = q11EdgeS004G022082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082E0AtanDown * q11EdgeS004G022082E0AtanH0) + (((-q11EdgeS004G022082E0AtanDown) * q11EdgeS004G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G022082E0AtanUp - q11EdgeS004G022082E0AtanDown)) = q11EdgeS004G022082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b5947d517ba54b8d : q11EdgeS004G022082E0AtanShifted.lo = N3.frac (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8a4c629671d6e02 : q11EdgeS004G022082E0AtanShifted.hi = N3.frac (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanShifted_exact : atanS q11EdgeS004G022082E0AtanReduced = q11EdgeS004G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082E0AtanReduced q11EdgeS004G022082E0AtanRatio q11EdgeS004G022082E0AtanIndex q11EdgeS004G022082E0AtanSeries q11EdgeS004G022082E0AtanShifted
    q11EdgeS004G022082E0AtanIndex_exact q11EdgeS004G022082E0AtanRatio_exact q11EdgeS004G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082E0AtanSeries.lo = N3.frac (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b909b9bbd02cc5
  have hBridge9 : q11EdgeS004G022082E0AtanSeries.hi = N3.frac (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11b65de7c138b73
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2067805784236390449696340275070274341996910389602056307642711117029252982035741322392376752024816552239782331798686910507591981570161488155691273745644860951619 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082E0AtanSeries.lo) = N3.frac (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2067805784216152206721996378841718584711940625936299647232193148205261111989371357807843323140412965194421599990261212458148498550263171449702819980014305719229 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082E0AtanSeries.hi) = N3.frac (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082E0AtanShifted.lo = N3.frac (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5947d517ba54b8d
  have hBridge21 : q11EdgeS004G022082E0AtanShifted.hi = N3.frac (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8a4c629671d6e02
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082E0AtanSeries.lo) = q11EdgeS004G022082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082E0AtanSeries.hi) = q11EdgeS004G022082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_428845b0a8f241ed : q11EdgeS004G022082E0AtanPositive.lo = N3.frac (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e9b89c09d2c7fc8 : q11EdgeS004G022082E0AtanPositive.hi = N3.frac (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E0AtanPositive_exact : atanP q11EdgeS004G022082E0AtanMagnitude = q11EdgeS004G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082E0AtanMagnitude q11EdgeS004G022082E0AtanReduced q11EdgeS004G022082E0AtanShifted q11EdgeS004G022082E0AtanPositive
    q11EdgeS004G022082E0AtanReduced_exact q11EdgeS004G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0AtanMagnitude = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (11909745459522814180769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7290000322572814180768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082E0AtanShifted.lo = N3.frac (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5947d517ba54b8d
  have hBridge24 : q11EdgeS004G022082E0AtanShifted.hi = N3.frac (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8a4c629671d6e02
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (155887689726232049212658996451881547738360055525527928388518388586966694865703882831825356510058604587590197436886452465431082043598330194575438336250174255041700252665192183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082E0AtanShifted.hi) = N3.frac (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (779438448629230176807806454703939561464501156773566971665274669136634492547408970017313226444013120919111621468236781209898965868531010412085900085599278683554967619982353709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082E0AtanShifted.lo) = N3.frac (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082E0AtanPositive.lo = N3.frac (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_428845b0a8f241ed
  have hBridge46 : q11EdgeS004G022082E0AtanPositive.hi = N3.frac (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e9b89c09d2c7fc8
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082E0AtanShifted.hi) = q11EdgeS004G022082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082E0AtanShifted.lo) = q11EdgeS004G022082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082E0AtanValue_exact : atanI q11EdgeS004G022082E0AtanArgument = q11EdgeS004G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082E0AtanArgument q11EdgeS004G022082E0AtanMagnitude q11EdgeS004G022082E0AtanPositive q11EdgeS004G022082E0AtanValue
    q11EdgeS004G022082E0AtanMagnitude_exact q11EdgeS004G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0AtanArgument = N3.frac (11909745459522814180769) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (11909745459522814180769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11909745459522814180769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082E0AtanPositive.lo = N3.frac (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_428845b0a8f241ed
  have hBridge10 : q11EdgeS004G022082E0AtanPositive.hi = N3.frac (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e9b89c09d2c7fc8
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1320257937959 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 348095695117973448923166985251193002739815671028694900489092443957192259913295075980560745497224833874463956899987566708567339190451402998732886661350211062011596069475975168 rfl
  have hInt13 : (505865823944067863072282964344272693888195167729669973265418249317965223825287592956991956281366748312029140448766493089146895540965443959913240863138824149057868882538979593 : Int) * 1099511627776 < ((1320257937959 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73189676118260009747530528730519008150466160297047537917407155116780159683986539232916115385119031150855159347229414430318921727004047087230494839402480137988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G022082E0AtanPositive.lo) = N3.frac (1320257937959) 1099511627776 := root129_rdn_cert (1320257937959 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1320257937961 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1756185219811507413022780518657041792346575558853411737182534233311956212682683695602748725883475187158600758617853601720514466051400346331040827018254765000714298463119998975 rfl
  have hInt17 : (2529329119722269384627435483557737483135042397351965336876665566171168661867710898903622648003045683959321989482086543188623899960468284888829652434282099589091962593557322451 : Int) * 1099511627776 ≤ (1320257937961 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 350241636369659880330707051251518262104833597775300454849963762057905885303724380464635578528244137967994822618231303973916838535876904098776080485508690999285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G022082E0AtanPositive.hi) = N3.frac (1320257937961) 1099511627776 := root129_rup_cert (1320257937961 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082E0AtanValue.lo = N3.frac (1320257937959) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082E0AtanValue.hi = N3.frac (1320257937961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1320257937959 : Int) * 1099511627776 = (1320257937959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082E0AtanPositive.lo) = q11EdgeS004G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1320257937961 : Int) * 1099511627776 = (1320257937961 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082E0AtanPositive.hi) = q11EdgeS004G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082E0 : EV := ⟨⟨((569733493051 : Rat) / 1099511627776), ((8902085829 : Rat) / 17179869184)⟩, ⟨((1731027361095 : Rat) / 2199023255552), ((1731027361097 : Rat) / 2199023255552)⟩, ⟨((1320257937959 : Rat) / 1099511627776), ((1320257937961 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082E0AtU_exact : edge q11EdgeS004G022082E0U q11EdgeS004G022082Y = q11EdgeS004G022082E0 := by
  refine q11Edge082_exact q11EdgeS004G022082E0U q11EdgeS004G022082Y q11EdgeS004G022082E0LogArgument q11EdgeS004G022082E0AtanArgument q11EdgeS004G022082E0LogValue q11EdgeS004G022082E0AtanValue q11EdgeS004G022082E0
    q11EdgeS004G022082E0LogArgument_exact q11EdgeS004G022082E0AtanArgument_exact q11EdgeS004G022082E0LogValue_exact q11EdgeS004G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E0U = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (11909745459522814180769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11909745459522814180769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082E0LogValue.lo = N3.frac (1731027361095) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082E0LogValue.hi = N3.frac (1731027361097) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1731027361095 : Int) * (2199023255552 : Int) = (1731027361095 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) = N3.frac (1731027361095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1731027361097 : Int) * (2199023255552 : Int) = (1731027361097 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) = N3.frac (1731027361097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082E0AtanValue.lo = N3.frac (1320257937959) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082E0AtanValue.hi = N3.frac (1320257937961) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1731027361095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-467995894457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-467995894457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11909745459522814180769 : Int) * (-467995894457 : Int) * (12785000283127209852121183682560000 : Int) = (-5573711979084573910926791843097433 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-5573711979084573910926791843097433) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1320257937959 : Int) * (9988281471193132696969674752 : Int) = (9530086231883945403882890625 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.lo) = N3.frac (9530086231883945403882890625) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5573711979084573910926791843097433 : Int) * 9988281471193132696969674752 + (9530086231883945403882890625 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (6624798397726876206043308156902567 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.lo)) = N3.frac (6624798397726876206043308156902567) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1731027361097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-467995894455 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-467995894455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2557000056625441970424236736512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11909745459522814180769 : Int) * (-467995894455 : Int) * (2557000056625441970424236736512000 : Int) = (-1114742395812150884001549242947179 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1114742395812150884001549242947179) (2557000056625441970424236736512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1320257937961 : Int) * (9988281471193132696969674752 : Int) = (9530086231898382107435859375 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.hi) = N3.frac (9530086231898382107435859375) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2557000056625441970424236736512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2557000056625441970424236736512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1114742395812150884001549242947179 : Int) * 9988281471193132696969674752 + (9530086231898382107435859375 : Int) * 2557000056625441970424236736512000) * (2557000056625441970424236736512000 : Int) = (1324959679553834935502030757052821 : Int) * 2557000056625441970424236736512000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.hi)) = N3.frac (1324959679553834935502030757052821) (2557000056625441970424236736512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (569733493051 : Int) * 12785000283127209852121183682560000 ≤ (6624798397726876206043308156902567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8425068737817778730227502512340992 rfl
  have hInt80 : (6624798397726876206043308156902567 : Int) * 1099511627776 < ((569733493051 : Int)+1) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359931545309431121893681170219007 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.lo))) = N3.frac (569733493051) 1099511627776 := root129_rdn_cert (569733493051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2557000056625441970424236736512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((569733493056 : Int)-1) * 2557000056625441970424236736512000 < (1324959679553834935502030757052821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758545764051413315529393198596095 rfl
  have hInt84 : (1324959679553834935502030757052821 : Int) * 1099511627776 ≤ (569733493056 : Int) * 2557000056625441970424236736512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1798454292574028654894843537915904 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.hi))) = N3.frac (569733493056) 1099511627776 := root129_rup_cert (569733493056 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082E0.g.lo = N3.frac (569733493051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (569733493051 : Int) * 1099511627776 = (569733493051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.lo))) = q11EdgeS004G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082E0.g.hi = N3.frac (8902085829) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (569733493056 : Int) * 17179869184 = (8902085829 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E0AtanValue.hi))) = q11EdgeS004G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082E0.l.lo = N3.frac (1731027361095) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1731027361095 : Int) * 2199023255552 = (1731027361095 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.lo) = q11EdgeS004G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082E0.l.hi = N3.frac (1731027361097) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1731027361097 : Int) * 2199023255552 = (1731027361097 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E0LogValue.hi) = q11EdgeS004G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082E0.a.lo = N3.frac (1320257937959) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1320257937959 : Int) * 1099511627776 = (1320257937959 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082E0AtanValue.lo = q11EdgeS004G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082E0.a.hi = N3.frac (1320257937961) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1320257937961 : Int) * 1099511627776 = (1320257937961 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082E0AtanValue.hi = q11EdgeS004G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082E0_exact : edge (q11EdgeS004G022082X) q11EdgeS004G022082Y = q11EdgeS004G022082E0 := by
  rw [q11EdgeS004G022082E0U_exact]
  exact q11EdgeS004G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
