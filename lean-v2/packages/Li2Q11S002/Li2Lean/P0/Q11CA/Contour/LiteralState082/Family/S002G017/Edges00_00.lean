/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082P00U : Rat := ((673172999475466636239 : Rat) / 314254124249208805000)
def q11EdgeS002G017082P00LogArgument : Rat := ((456036513152570321077874193698429548065121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082P00AtanArgument : Rat := ((673172999475466636239 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082P00U_exact : q11EdgeS002G017082X - pinnedEdge 0 = q11EdgeS002G017082P00U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (8 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (673172999475466636239 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 0) = N3.frac (673172999475466636239) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P00U = N3.frac (673172999475466636239) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673172999475466636239 : Int) * 314254124249208805000 = (673172999475466636239 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 0) = q11EdgeS002G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P00LogArgument_exact : q11EdgeS002G017082P00U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P00LogArgument := by
  have hBridge1 : q11EdgeS002G017082P00U = N3.frac (673172999475466636239) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673172999475466636239 : Int) * (673172999475466636239 : Int) * (98755654607637165478828668489528025000000 : Int) = (453161887222796604108967943698429548065121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082P00U * q11EdgeS002G017082P00U) = N3.frac (453161887222796604108967943698429548065121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00U ^ 2) = (q11EdgeS002G017082P00U * q11EdgeS002G017082P00U) := pow_two q11EdgeS002G017082P00U
  have hBridge8 : (q11EdgeS002G017082P00U ^ 2) = N3.frac (453161887222796604108967943698429548065121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((453161887222796604108967943698429548065121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P00U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P00LogArgument = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 = (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P00U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P00AtanArgument_exact : q11EdgeS002G017082P00U / q11EdgeS002G017082Y = q11EdgeS002G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P00U = N3.frac (673172999475466636239) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673172999475466636239 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (673172999475466636239 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P00U / q11EdgeS002G017082Y) = N3.frac (673172999475466636239) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P00AtanArgument = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673172999475466636239 : Int) * 53615538137500000000 = (673172999475466636239 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P00U / q11EdgeS002G017082Y) = q11EdgeS002G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P00LogK : Int := 2
def q11EdgeS002G017082P00LogDown : Rat := ((1269338578367 : Rat) / 1099511627776)
def q11EdgeS002G017082P00LogUp : Rat := ((19833415287 : Rat) / 17179869184)
def q11EdgeS002G017082P00LogY : Rat := ((169826950591 : Rat) / 2368850206143)
theorem q11EdgeS002G017082P00LogK_exact : logRed q11EdgeS002G017082P00LogArgument = q11EdgeS002G017082P00LogK := by
  have hBridge1 : q11EdgeS002G017082P00LogArgument = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-47004391583129566871640204154476839018719 : Int) * 456036513152570321077874193698429548065121 + (217058141385361476556546743651112136546510 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P00LogArgument.num = (456036513152570321077874193698429548065121 : Int) ∧ q11EdgeS002G017082P00LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (-47004391583129566871640204154476839018719) (217058141385361476556546743651112136546510) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 456036513152570321077874193698429548065121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (456036513152570321077874193698429548065121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 456036513152570321077874193698429548065121 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456036513152570321077874193698429548065121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P00LogArgument / pow2z (2 : Int)) = N3.frac (456036513152570321077874193698429548065121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (395022618430548661915314673958112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395022618430548661915314673958112099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (456036513152570321077874193698429548065121 : Int) * 3 ≤ (4 : Int) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211980934264483684427636114737159755804637 rfl
  have hBridge42 : (q11EdgeS002G017082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (395022618430548661915314673958112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395022618430548661915314673958112099999999 rfl
  have hInt45 : (2 : Int) * 395022618430548661915314673958112100000000 ≤ (456036513152570321077874193698429548065121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578064302596613639402993233179064444195363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 456036513152570321077874193698429548065121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G017082P00LogDown_exact : rdn (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK) = q11EdgeS002G017082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogArgument = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456036513152570321077874193698429548065121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK) = N3.frac (456036513152570321077874193698429548065121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269338578367 : Int) * 395022618430548661915314673958112100000000 ≤ (456036513152570321077874193698429548065121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231295927240773983659664126716281260400896 rfl
  have hInt18 : (456036513152570321077874193698429548065121 : Int) * 1099511627776 < ((1269338578367 : Int)+1) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163726691189774678255650547241830839599103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK)) = N3.frac (1269338578367) 1099511627776 := root129_rdn_cert (1269338578367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P00LogDown = N3.frac (1269338578367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269338578367 : Int) * 1099511627776 = (1269338578367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK)) = q11EdgeS002G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P00LogUp_exact : rup (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK) = q11EdgeS002G017082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogArgument = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456036513152570321077874193698429548065121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (456036513152570321077874193698429548065121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK) = N3.frac (456036513152570321077874193698429548065121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269338578368 : Int)-1) * 395022618430548661915314673958112100000000 < (456036513152570321077874193698429548065121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231295927240773983659664126716281260400895 rfl
  have hInt18 : (456036513152570321077874193698429548065121 : Int) * 1099511627776 ≤ (1269338578368 : Int) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163726691189774678255650547241830839599104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK)) = N3.frac (1269338578368) 1099511627776 := root129_rup_cert (1269338578368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P00LogUp = N3.frac (19833415287) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269338578368 : Int) * 17179869184 = (19833415287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P00LogArgument / pow2z q11EdgeS002G017082P00LogK)) = q11EdgeS002G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P00LogY_exact : logCoordinate q11EdgeS002G017082P00LogDown = q11EdgeS002G017082P00LogY := by
  have hBridge1 : q11EdgeS002G017082P00LogDown = N3.frac (1269338578367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1269338578367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (169826950591 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P00LogDown - (1 : Rat)) = N3.frac (169826950591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1269338578367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2368850206143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P00LogDown + (1 : Rat)) = N3.frac (2368850206143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169826950591 : Int) * 1099511627776 * (2368850206143 : Int) = (169826950591 : Int) * 1099511627776 * (2368850206143 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P00LogDown - (1 : Rat)) / (q11EdgeS002G017082P00LogDown + (1 : Rat))) = N3.frac (169826950591) (2368850206143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P00LogDown = ((q11EdgeS002G017082P00LogDown - (1 : Rat)) / (q11EdgeS002G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P00LogDown = N3.frac (169826950591) (2368850206143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt23 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169826950591 : Int) * 2368850206143 = (169826950591 : Int) * 2368850206143 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P00LogDown = q11EdgeS002G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P00LogH0 : Rat := ((715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396 : Rat) / 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955)
def q11EdgeS002G017082P00LogH1 : Rat := ((42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361 : Rat) / 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795)
def q11EdgeS002G017082P00LogH2 : Rat := ((4551902082718308023635669823010982485975136302088904384135531269612855491616 : Rat) / 22675927985853711076471003065856983513492214487048361623089872441506616278955)
def q11EdgeS002G017082P00LogH3 : Rat := ((115920901485191314494444458582632436036075204811965 : Rat) / 808201899188321985451022186814901668072050284059759)
def q11EdgeS002G017082P00LogH4 : Rat := ((2295760556626089301538684 : Rat) / 20575321430193689848100313)
def q11EdgeS002G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P00LogP1 : Rat := ((28841193147037955249281 : Rat) / 5611451299143733594936449)
def q11EdgeS002G017082P00LogP2 : Rat := ((831814422144749112959913148355561982851016961 : Rat) / 31488385682661895537052812473307857197612348729601)
def q11EdgeS002G017082P00LogP3 : Rat := ((23990520411568474882481810899315225710442426787855923262839114055041 : Rat) / 176695542746912034362111712201482988416822450548428791868232772271480126849)
def q11EdgeS002G017082P00LogP4 : Rat := ((691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521 : Rat) / 991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201)
def q11EdgeS002G017082P00LogP5 : Rat := ((19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401 : Rat) / 5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249)
def q11EdgeS002G017082P00LogP6 : Rat := ((575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681 : Rat) / 31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801)
theorem q11EdgeS002G017082P00LogH6_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 6 0 = q11EdgeS002G017082P00LogH6 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P00LogH5_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 5 1 = q11EdgeS002G017082P00LogH5 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5611451299143733594936449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH6)) = q11EdgeS002G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 5 0 q11EdgeS002G017082P00LogH6 q11EdgeS002G017082P00LogH5 q11EdgeS002G017082P00LogH6_exact hBridge32
theorem q11EdgeS002G017082P00LogH4_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 4 2 = q11EdgeS002G017082P00LogH4 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH4 = N3.frac (2295760556626089301538684) (20575321430193689848100313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61725964290581069544300939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (1 : Int) * (61725964290581069544300939 : Int) = (28841193147037955249281 : Int) * 5611451299143733594936449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH5) = N3.frac (28841193147037955249281) (61725964290581069544300939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61725964290581069544300939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20575321430193689848100313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61725964290581069544300939 + (28841193147037955249281 : Int) * 9) * (20575321430193689848100313 : Int) = (2295760556626089301538684 : Int) * 9 * 61725964290581069544300939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH5)) = N3.frac (2295760556626089301538684) (20575321430193689848100313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20575321430193689848100313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20575321430193689848100313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2295760556626089301538684 : Int) * 20575321430193689848100313 = (2295760556626089301538684 : Int) * 20575321430193689848100313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH5)) = q11EdgeS002G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 4 1 q11EdgeS002G017082P00LogH5 q11EdgeS002G017082P00LogH4 q11EdgeS002G017082P00LogH5_exact hBridge32
theorem q11EdgeS002G017082P00LogH3_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 3 3 = q11EdgeS002G017082P00LogH3 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH3 = N3.frac (115920901485191314494444458582632436036075204811965) (808201899188321985451022186814901668072050284059759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH4 = N3.frac (2295760556626089301538684) (20575321430193689848100313) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20575321430193689848100313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115457414169760283635860312402128809724578612008537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (2295760556626089301538684 : Int) * (115457414169760283635860312402128809724578612008537 : Int) = (66212473633004408369163740071946615928084686204 : Int) * 5611451299143733594936449 * 20575321430193689848100313 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH4) = N3.frac (66212473633004408369163740071946615928084686204) (115457414169760283635860312402128809724578612008537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115457414169760283635860312402128809724578612008537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (808201899188321985451022186814901668072050284059759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115457414169760283635860312402128809724578612008537 + (66212473633004408369163740071946615928084686204 : Int) * 7) * (808201899188321985451022186814901668072050284059759 : Int) = (115920901485191314494444458582632436036075204811965 : Int) * 7 * 115457414169760283635860312402128809724578612008537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH4)) = N3.frac (115920901485191314494444458582632436036075204811965) (808201899188321985451022186814901668072050284059759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (808201899188321985451022186814901668072050284059759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (808201899188321985451022186814901668072050284059759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115920901485191314494444458582632436036075204811965 : Int) * 808201899188321985451022186814901668072050284059759 = (115920901485191314494444458582632436036075204811965 : Int) * 808201899188321985451022186814901668072050284059759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH4)) = q11EdgeS002G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 3 2 q11EdgeS002G017082P00LogH4 q11EdgeS002G017082P00LogH3 q11EdgeS002G017082P00LogH4_exact hBridge32
theorem q11EdgeS002G017082P00LogH2_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 2 4 = q11EdgeS002G017082P00LogH2 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH2 = N3.frac (4551902082718308023635669823010982485975136302088904384135531269612855491616) (22675927985853711076471003065856983513492214487048361623089872441506616278955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH3 = N3.frac (115920901485191314494444458582632436036075204811965) (808201899188321985451022186814901668072050284059759) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (808201899188321985451022186814901668072050284059759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4535185597170742215294200613171396702698442897409672324617974488301323255791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (115920901485191314494444458582632436036075204811965 : Int) * (4535185597170742215294200613171396702698442897409672324617974488301323255791 : Int) = (3343297109513161668293841967917156655338680935846411903511356262306447165 : Int) * 5611451299143733594936449 * 808201899188321985451022186814901668072050284059759 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH3) = N3.frac (3343297109513161668293841967917156655338680935846411903511356262306447165) (4535185597170742215294200613171396702698442897409672324617974488301323255791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4535185597170742215294200613171396702698442897409672324617974488301323255791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22675927985853711076471003065856983513492214487048361623089872441506616278955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4535185597170742215294200613171396702698442897409672324617974488301323255791 + (3343297109513161668293841967917156655338680935846411903511356262306447165 : Int) * 5) * (22675927985853711076471003065856983513492214487048361623089872441506616278955 : Int) = (4551902082718308023635669823010982485975136302088904384135531269612855491616 : Int) * 5 * 4535185597170742215294200613171396702698442897409672324617974488301323255791 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH3)) = N3.frac (4551902082718308023635669823010982485975136302088904384135531269612855491616) (22675927985853711076471003065856983513492214487048361623089872441506616278955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22675927985853711076471003065856983513492214487048361623089872441506616278955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22675927985853711076471003065856983513492214487048361623089872441506616278955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4551902082718308023635669823010982485975136302088904384135531269612855491616 : Int) * 22675927985853711076471003065856983513492214487048361623089872441506616278955 = (4551902082718308023635669823010982485975136302088904384135531269612855491616 : Int) * 22675927985853711076471003065856983513492214487048361623089872441506616278955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH3)) = q11EdgeS002G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 2 3 q11EdgeS002G017082P00LogH3 q11EdgeS002G017082P00LogH2 q11EdgeS002G017082P00LogH3_exact hBridge32
theorem q11EdgeS002G017082P00LogH1_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 1 5 = q11EdgeS002G017082P00LogH1 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH1 = N3.frac (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361) (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH2 = N3.frac (4551902082718308023635669823010982485975136302088904384135531269612855491616) (22675927985853711076471003065856983513492214487048361623089872441506616278955) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22675927985853711076471003065856983513492214487048361623089872441506616278955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (4551902082718308023635669823010982485975136302088904384135531269612855491616 : Int) * (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) = (131282287154083061080968470987318685268298915718453342293181676859286535018924221506098515085528096 : Int) * 5611451299143733594936449 * 22675927985853711076471003065856983513492214487048361623089872441506616278955 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH2) = N3.frac (131282287154083061080968470987318685268298915718453342293181676859286535018924221506098515085528096) (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 + (131282287154083061080968470987318685268298915718453342293181676859286535018924221506098515085528096 : Int) * 3) * (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) = (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361 : Int) * 3 * 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH2)) = N3.frac (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361) (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361 : Int) * 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 = (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361 : Int) * 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH2)) = q11EdgeS002G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 1 4 q11EdgeS002G017082P00LogH2 q11EdgeS002G017082P00LogH1 q11EdgeS002G017082P00LogH2_exact hBridge32
theorem q11EdgeS002G017082P00LogH0_exact : hsum (q11EdgeS002G017082P00LogY ^ 2) 0 6 = q11EdgeS002G017082P00LogH0 := by
  have hBridge1 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt2 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge6 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge8 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P00LogH0 = N3.frac (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396) (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P00LogH1 = N3.frac (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361) (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795) := rfl
  have hInt19 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28841193147037955249281 : Int) * (42546237472323600825067863013460538910701068345767065788685852122764931661764514155864277855779238361 : Int) * (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) = (1227084252619028891331541462161367851600656351952327983530481155662112848121923473596084502067309705716171861225496072868441 : Int) * 5611451299143733594936449 * 127244865555508553291960683627419660676298308290145837339178011337716935380236769803074538022081130795 := rfl
  have hBridge23 : ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH1) = N3.frac (1227084252619028891331541462161367851600656351952327983530481155662112848121923473596084502067309705716171861225496072868441) (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 + (1227084252619028891331541462161367851600656351952327983530481155662112848121923473596084502067309705716171861225496072868441 : Int) * 1) * (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) = (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396 : Int) * 1 * 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH1)) = N3.frac (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396) (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396 : Int) * 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 = (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396 : Int) * 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P00LogY ^ 2) * q11EdgeS002G017082P00LogH1)) = q11EdgeS002G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 0 5 q11EdgeS002G017082P00LogH1 q11EdgeS002G017082P00LogH0 q11EdgeS002G017082P00LogH1_exact hBridge32
theorem q11EdgeS002G017082P00LogP0_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P00LogP0 := by
  have hBridge1 : q11EdgeS002G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P00LogP1_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P00LogP1 := by
  have hBridge1 : q11EdgeS002G017082P00LogP1 = N3.frac (28841193147037955249281) (5611451299143733594936449) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28841193147037955249281 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 1 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP0 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28841193147037955249281 : Int) * 5611451299143733594936449 = (28841193147037955249281 : Int) * 5611451299143733594936449 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP0 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 0 q11EdgeS002G017082P00LogP0 q11EdgeS002G017082P00LogP1 q11EdgeS002G017082P00LogP0_exact hBridge19
theorem q11EdgeS002G017082P00LogP2_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P00LogP2 := by
  have hBridge1 : q11EdgeS002G017082P00LogP2 = N3.frac (831814422144749112959913148355561982851016961) (31488385682661895537052812473307857197612348729601) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP1 = N3.frac (28841193147037955249281) (5611451299143733594936449) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31488385682661895537052812473307857197612348729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28841193147037955249281 : Int) * (28841193147037955249281 : Int) * (31488385682661895537052812473307857197612348729601 : Int) = (831814422144749112959913148355561982851016961 : Int) * 5611451299143733594936449 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP1 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (831814422144749112959913148355561982851016961) (31488385682661895537052812473307857197612348729601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31488385682661895537052812473307857197612348729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31488385682661895537052812473307857197612348729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (831814422144749112959913148355561982851016961 : Int) * 31488385682661895537052812473307857197612348729601 = (831814422144749112959913148355561982851016961 : Int) * 31488385682661895537052812473307857197612348729601 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP1 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 1 q11EdgeS002G017082P00LogP1 q11EdgeS002G017082P00LogP2 q11EdgeS002G017082P00LogP1_exact hBridge19
theorem q11EdgeS002G017082P00LogP3_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P00LogP3 := by
  have hBridge1 : q11EdgeS002G017082P00LogP3 = N3.frac (23990520411568474882481810899315225710442426787855923262839114055041) (176695542746912034362111712201482988416822450548428791868232772271480126849) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP2 = N3.frac (831814422144749112959913148355561982851016961) (31488385682661895537052812473307857197612348729601) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (31488385682661895537052812473307857197612348729601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176695542746912034362111712201482988416822450548428791868232772271480126849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (831814422144749112959913148355561982851016961 : Int) * (28841193147037955249281 : Int) * (176695542746912034362111712201482988416822450548428791868232772271480126849 : Int) = (23990520411568474882481810899315225710442426787855923262839114055041 : Int) * 31488385682661895537052812473307857197612348729601 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP2 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (23990520411568474882481810899315225710442426787855923262839114055041) (176695542746912034362111712201482988416822450548428791868232772271480126849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176695542746912034362111712201482988416822450548428791868232772271480126849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176695542746912034362111712201482988416822450548428791868232772271480126849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23990520411568474882481810899315225710442426787855923262839114055041 : Int) * 176695542746912034362111712201482988416822450548428791868232772271480126849 = (23990520411568474882481810899315225710442426787855923262839114055041 : Int) * 176695542746912034362111712201482988416822450548428791868232772271480126849 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP2 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 2 q11EdgeS002G017082P00LogP2 q11EdgeS002G017082P00LogP3 q11EdgeS002G017082P00LogP2_exact hBridge19
theorem q11EdgeS002G017082P00LogP4_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P00LogP4 := by
  have hBridge1 : q11EdgeS002G017082P00LogP4 = N3.frac (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521) (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP3 = N3.frac (23990520411568474882481810899315225710442426787855923262839114055041) (176695542746912034362111712201482988416822450548428791868232772271480126849) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (176695542746912034362111712201482988416822450548428791868232772271480126849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23990520411568474882481810899315225710442426787855923262839114055041 : Int) * (28841193147037955249281 : Int) * (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 : Int) = (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521 : Int) * 176695542746912034362111712201482988416822450548428791868232772271480126849 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP3 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521) (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521 : Int) * 991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 = (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521 : Int) * 991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP3 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 3 q11EdgeS002G017082P00LogP3 q11EdgeS002G017082P00LogP4 q11EdgeS002G017082P00LogP3_exact hBridge19
theorem q11EdgeS002G017082P00LogP5_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P00LogP5 := by
  have hBridge1 : q11EdgeS002G017082P00LogP5 = N3.frac (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401) (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP4 = N3.frac (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521) (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (691915232888002883484478035041845779065402137995998099465084999718753335461783271909675521 : Int) * (28841193147037955249281 : Int) * (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 : Int) = (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401 : Int) * 991518432900066649028265067226646706568558246416720810435153335099093002962883920543437958613619201 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP4 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401) (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401 : Int) * 5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 = (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401 : Int) * 5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP4 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 4 q11EdgeS002G017082P00LogP4 q11EdgeS002G017082P00LogP5 q11EdgeS002G017082P00LogP4_exact hBridge19
theorem q11EdgeS002G017082P00LogP6_exact : (q11EdgeS002G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P00LogP6 := by
  have hBridge1 : q11EdgeS002G017082P00LogP6 = N3.frac (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681) (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801) := rfl
  have hBridge2 : q11EdgeS002G017082P00LogP5 = N3.frac (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401) (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249) := rfl
  have hBridge3 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hInt4 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge8 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge10 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge9.trans hBridge8
  have hInt11 : (5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19955660873100639596814352704117808503126134516980113689067582329306605160023954879938573440592982126315378550401 : Int) * (28841193147037955249281 : Int) * (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 : Int) = (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681 : Int) * 5563857398422037843682715966480492648101215342054958452911906642583116804203953713676006216824410159959332777012903481157249 * 5611451299143733594936449 := rfl
  have hBridge15 : (q11EdgeS002G017082P00LogP5 * (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681) (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681 : Int) * 31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 = (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681 : Int) * 31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 := rfl
  have hBridge19 : (q11EdgeS002G017082P00LogP5 * (q11EdgeS002G017082P00LogY ^ 2)) = q11EdgeS002G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00LogY ^ 2) 5 q11EdgeS002G017082P00LogP5 q11EdgeS002G017082P00LogP6 q11EdgeS002G017082P00LogP5_exact hBridge19
def q11EdgeS002G017082P00LogPositive : QI := ⟨((841084732015 : Rat) / 549755813888), ((52567795751 : Rat) / 34359738368)⟩
theorem q11EdgeS002G017082P00LogPositive_exact : logPos q11EdgeS002G017082P00LogArgument q11EdgeS002G017082P00LogK = q11EdgeS002G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P00LogArgument q11EdgeS002G017082P00LogK q11EdgeS002G017082P00LogDown q11EdgeS002G017082P00LogUp q11EdgeS002G017082P00LogY q11EdgeS002G017082P00LogH0 q11EdgeS002G017082P00LogP6 q11EdgeS002G017082P00LogPositive
    q11EdgeS002G017082P00LogDown_exact q11EdgeS002G017082P00LogUp_exact q11EdgeS002G017082P00LogY_exact q11EdgeS002G017082P00LogH0_exact q11EdgeS002G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00LogDown = N3.frac (1269338578367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P00LogUp = N3.frac (19833415287) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G017082P00LogY = N3.frac (169826950591) (2368850206143) := rfl
  have hBridge7 : q11EdgeS002G017082P00LogH0 = N3.frac (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396) (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955) := rfl
  have hBridge8 : q11EdgeS002G017082P00LogP6 = N3.frac (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681) (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1269338578367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269338578366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2368850206143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368850206142 rfl
  have hInt15 : (0 : Int) * 2368850206143 ≤ (169826950591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169826950591 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G017082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169826950591 : Int) * (715255450383447218830613423827157924357923291915671996107225166953828769387629316728683548994533280233830544911214776154715396 : Int) * (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) = (121469652032213142836602950726516090943887154295530897821464072766379604397067257298705230827569131111375896877303478271815976528158999036 : Int) * 2368850206143 * 714028366130828189939281882364996556506322635563719668123694685798166656539507393255087464492465970528114373049989280081846955 := rfl
  have hBridge21 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0) = N3.frac (121469652032213142836602950726516090943887154295530897821464072766379604397067257298705230827569131111375896877303478271815976528158999036) (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (121469652032213142836602950726516090943887154295530897821464072766379604397067257298705230827569131111375896877303478271815976528158999036 : Int) * (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) = (242939304064426285673205901453032181887774308591061795642928145532759208794134514597410461655138262222751793754606956543631953056317998072 : Int) * 1 * 1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) = N3.frac (242939304064426285673205901453032181887774308591061795642928145532759208794134514597410461655138262222751793754606956543631953056317998072) (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73958618063108071354373494795661768358377335882245733661729959437734492820540180389184843965913759117341387233967769955951349718646050269056237722892892308644543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169826950591 : Int) * (575545069617883625463964585124541085371383246764654583967794763038244238614882548669850142199186092698685816689599592924851350377511681 : Int) * (73958618063108071354373494795661768358377335882245733661729959437734492820540180389184843965913759117341387233967769955951349718646050269056237722892892308644543 : Int) = (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 2368850206143 * 31221314826625818033749493578926446806569775137949881756686782391899491401820851613073444874987699623341293783702406442867289345739250129949130668801 := rfl
  have hBridge31 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) = N3.frac (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471) (73958618063108071354373494795661768358377335882245733661729959437734492820540180389184843965913759117341387233967769955951349718646050269056237722892892308644543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2368850206143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169826950591 : Int) * (169826950591 : Int) * (5611451299143733594936449 : Int) = (28841193147037955249281 : Int) * 2368850206143 * 2368850206143 := rfl
  have hBridge36 : (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) = N3.frac (28841193147037955249281) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G017082P00LogY ^ 2) = (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogY) := pow_two q11EdgeS002G017082P00LogY
  have hBridge38 : (q11EdgeS002G017082P00LogY ^ 2) = N3.frac (28841193147037955249281) (5611451299143733594936449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5611451299143733594936449 - (28841193147037955249281 : Int) * 1) * (5611451299143733594936449 : Int) = (5582610105996695639687168 : Int) * 1 * 5611451299143733594936449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2)) = N3.frac (5582610105996695639687168) (5611451299143733594936449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73958618063108071354373494795661768358377335882245733661729959437734492820540180389184843965913759117341387233967769955951349718646050269056237722892892308644543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5611451299143733594936449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73578492731044403869562399221130176899277461368368769676076452774542957970105271195993022977520698595428171198853030277651181835829936240904969423781239745150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5582610105996695639687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 5611451299143733594936449 * (73578492731044403869562399221130176899277461368368769676076452774542957970105271195993022977520698595428171198853030277651181835829936240904969423781239745150976 : Int) = (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 73958618063108071354373494795661768358377335882245733661729959437734492820540180389184843965913759117341387233967769955951349718646050269056237722892892308644543 * (5582610105996695639687168 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))) = N3.frac (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471) (73578492731044403869562399221130176899277461368368769676076452774542957970105271195993022977520698595428171198853030277651181835829936240904969423781239745150976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73578492731044403869562399221130176899277461368368769676076452774542957970105271195993022977520698595428171198853030277651181835829936240904969423781239745150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * (36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 : Int) = (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 1 * 73578492731044403869562399221130176899277461368368769676076452774542957970105271195993022977520698595428171198853030277651181835829936240904969423781239745150976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2)))) = N3.frac (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471) (36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G017082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G017082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((19833415287 : Int) * 1099511627776 - (1269338578367 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269338578367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1269338578367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1269338578367 : Int) = (1 : Int) * 1099511627776 * (1269338578367 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) / q11EdgeS002G017082P00LogDown) = N3.frac (1) (1269338578367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((242939304064426285673205901453032181887774308591061795642928145532759208794134514597410461655138262222751793754606956543631953056317998072 : Int) * 36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 - (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565) * (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) = (2034353121020767816665078301648772748931236150593382365847117442764680783134083709392568037875882806937345262435408457726369556146327365474134820527468116904623809 : Int) * 1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 * 36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) = N3.frac (2034353121020767816665078301648772748931236150593382365847117442764680783134083709392568037875882806937345262435408457726369556146327365474134820527468116904623809) (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G017082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2034353121020767816665078301648772748931236150593382365847117442764680783134083709392568037875882806937345262435408457726369556146327365474134820527468116904623809 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) * (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Int) = (2066577164056272838955450128910955518076678313401360050331284978967591110254877591359118579146180831811387196609895596388019091351881579324039205654071236849630704565853983922417 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogK : Rat) * L2.lo)) = N3.frac (2066577164056272838955450128910955518076678313401360050331284978967591110254877591359118579146180831811387196609895596388019091351881579324039205654071236849630704565853983922417) (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((242939304064426285673205901453032181887774308591061795642928145532759208794134514597410461655138262222751793754606956543631953056317998072 : Int) * 36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 + (97743064100889977711656663048919252486915415533626154636680341957724457354640072870222792870635500645154062041577113251222443456581305446712353471 : Int) * 1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565) * (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) = (2034353121020843078824435986931610724561783818417797290717078334903751026997391157224731110731992878487855651770905226354141570523530806755596388132662085416796479 : Int) * 1691426242300961837044983445693707169247487523137984398846677702475780698835081167535986508046473207155936295176548309765823323263926844565 * 36789246365522201934781199610565088449638730684184384838038226387271478985052635597996511488760349297714085599426515138825590917914968120452484711890619872575488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) = N3.frac (2034353121020843078824435986931610724561783818417797290717078334903751026997391157224731110731992878487855651770905226354141570523530806755596388132662085416796479) (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269338578367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2034353121020843078824435986931610724561783818417797290717078334903751026997391157224731110731992878487855651770905226354141570523530806755596388132662085416796479 : Int) * 1269338578367 + (1 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) * (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) = (2034353121032001535750048228154449434598441786020872407530460509042740647503583893993086488260936329042976563038041194958367123219761138032804864457438764348621119 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 * 1269338578367 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) / q11EdgeS002G017082P00LogDown)) = N3.frac (2034353121032001535750048228154449434598441786020872407530460509042740647503583893993086488260936329042976563038041194958367123219761138032804864457438764348621119) (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G017082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2034353121032001535750048228154449434598441786020872407530460509042740647503583893993086488260936329042976563038041194958367123219761138032804864457438764348621119 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880) * (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Int) = (2066577164057344169895057524675032588423223261896044761767515151020440101715180861595965263526096455620828630940738397118842361480607793658104237557983320751679361337337956214543 : Int) * 14163859850726047744890761850067559053110911313410988162644717159099519409245264705228656923172734479619922955779208328447852503397262726374206614077888650941562880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) / q11EdgeS002G017082P00LogDown)) + ((q11EdgeS002G017082P00LogK : Rat) * L2.hi)) = N3.frac (2066577164057344169895057524675032588423223261896044761767515151020440101715180861595965263526096455620828630940738397118842361480607793658104237557983320751679361337337956214543) (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682169464030 : Int) * 1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 ≤ (2066577164056272838955450128910955518076678313401360050331284978967591110254877591359118579146180831811387196609895596388019091351881579324039205654071236849630704565853983922417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688334143413652944003032932559088710482048624975742293675725521774909617720486111621776179368395912579563532067211133464710637973884714666490274041011289031869250071248966254592 rfl
  have hInt114 : (2066577164056272838955450128910955518076678313401360050331284978967591110254877591359118579146180831811387196609895596388019091351881579324039205654071236849630704565853983922417 : Int) * 1099511627776 < ((1682169464030 : Int)+1) * 1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662436792667856431081916737285305883053461563452277054721025611104301751722002053778600800762060485394443402649891711579220608153936513968745189490281497656130749928751033745407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogK : Rat) * L2.lo))) = N3.frac (1682169464030) 1099511627776 := root129_rdn_cert (1682169464030 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682169464032 : Int)-1) * 1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 < (2066577164057344169895057524675032588423223261896044761767515151020440101715180861595965263526096455620828630940738397118842361480607793658104237557983320751679361337337956214543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515504032626662835846710145761590853887406391698002240111512487733670193009308942130939935491353013050733750868404444235896371736170561743002604047522850312536484081189013946367 rfl
  have hInt118 : (2066577164057344169895057524675032588423223261896044761767515151020440101715180861595965263526096455620828630940738397118842361480607793658104237557983320751679361337337956214543 : Int) * 1099511627776 ≤ (1682169464032 : Int) * 1350770936081509375084949669844394593535510188428019348396751132879211369442488165400376980130456397974006934717102845043931246127821228635235463531292786688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835266903454846539238239524082803739648103796730017108285238645145541176433179223269437044639103384923273183848698400808034874391650666892232859483769936375463515918810986053632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) / q11EdgeS002G017082P00LogDown)) + ((q11EdgeS002G017082P00LogK : Rat) * L2.hi))) = N3.frac (1682169464032) 1099511627776 := root129_rup_cert (1682169464032 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G017082P00LogPositive.lo = N3.frac (841084732015) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G017082P00LogPositive.hi = N3.frac (52567795751) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682169464030 : Int) * 549755813888 = (841084732015 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogK : Rat) * L2.lo))) = q11EdgeS002G017082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682169464032 : Int) * 34359738368 = (52567795751 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P00LogY * q11EdgeS002G017082P00LogP6) / ((1 : Rat) - (q11EdgeS002G017082P00LogY ^ 2))))) + ((q11EdgeS002G017082P00LogUp - q11EdgeS002G017082P00LogDown) / q11EdgeS002G017082P00LogDown)) + ((q11EdgeS002G017082P00LogK : Rat) * L2.hi))) = q11EdgeS002G017082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G017082P00LogValue : QI := ⟨((841084732015 : Rat) / 549755813888), ((52567795751 : Rat) / 34359738368)⟩
theorem q11EdgeS002G017082P00LogValue_exact : logI q11EdgeS002G017082P00LogArgument = q11EdgeS002G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P00LogArgument q11EdgeS002G017082P00LogK q11EdgeS002G017082P00LogPositive q11EdgeS002G017082P00LogValue q11EdgeS002G017082P00LogK_exact q11EdgeS002G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00LogArgument = N3.frac (456036513152570321077874193698429548065121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (456036513152570321077874193698429548065121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456036513152570321077874193698429548065120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P00LogPositive.lo = N3.frac (841084732015) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G017082P00LogPositive.hi = N3.frac (52567795751) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G017082P00LogValue.lo = N3.frac (841084732015) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G017082P00LogValue.hi = N3.frac (52567795751) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (841084732015 : Int) * 549755813888 = (841084732015 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G017082P00LogPositive.lo = q11EdgeS002G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52567795751 : Int) * 34359738368 = (52567795751 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G017082P00LogPositive.hi = q11EdgeS002G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P00AtanMagnitude : Rat := ((673172999475466636239 : Rat) / 53615538137500000000)
def q11EdgeS002G017082P00AtanReduced : Rat := ((53615538137500000000 : Rat) / 673172999475466636239)
def q11EdgeS002G017082P00AtanRatio : Rat := ((53615538137500000000 : Rat) / 673172999475466636239)
def q11EdgeS002G017082P00AtanDown : Rat := ((87571705427 : Rat) / 1099511627776)
def q11EdgeS002G017082P00AtanUp : Rat := ((21892926357 : Rat) / 274877906944)
def q11EdgeS002G017082P00AtanIndex : Nat := 0
theorem q11EdgeS002G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P00AtanArgument = q11EdgeS002G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P00AtanArgument = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (673172999475466636239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673172999475466636239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P00AtanMagnitude = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673172999475466636239 : Int) * 53615538137500000000 = (673172999475466636239 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082P00AtanArgument = q11EdgeS002G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P00AtanMagnitude = q11EdgeS002G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P00AtanMagnitude = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (673172999475466636239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619557461337966636238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (673172999475466636239 : Int) = (53615538137500000000 : Int) * 1 * (673172999475466636239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P00AtanMagnitude) = N3.frac (53615538137500000000) (673172999475466636239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P00AtanReduced = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hInt14 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 673172999475466636239 = (53615538137500000000 : Int) * 673172999475466636239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P00AtanMagnitude) = q11EdgeS002G017082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P00AtanIndex_exact : atIdx q11EdgeS002G017082P00AtanReduced = q11EdgeS002G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P00AtanReduced = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673172999475466636239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673172999475466636238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 673172999475466636239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244248694375466636238 rfl
  have hBridge13 : q11EdgeS002G017082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P00AtanIndex]
theorem q11EdgeS002G017082P00AtanRatio_exact : (q11EdgeS002G017082P00AtanReduced - (q11EdgeS002G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P00AtanReduced * ((q11EdgeS002G017082P00AtanIndex : Rat) / 4)) = q11EdgeS002G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P00AtanReduced = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 673172999475466636239) * (673172999475466636239 : Int) = (53615538137500000000 : Int) * 673172999475466636239 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P00AtanReduced - ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (673172999475466636239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673172999475466636239 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P00AtanReduced * ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P00AtanReduced * ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (673172999475466636239 : Int) = (53615538137500000000 : Int) * 673172999475466636239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P00AtanReduced - ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P00AtanReduced * ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (673172999475466636239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P00AtanRatio = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hInt35 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673172999475466636239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 673172999475466636239 = (53615538137500000000 : Int) * 673172999475466636239 := rfl
  have hBridge38 : ((q11EdgeS002G017082P00AtanReduced - ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P00AtanReduced * ((q11EdgeS002G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P00AtanDown_exact : rdn q11EdgeS002G017082P00AtanRatio = q11EdgeS002G017082P00AtanDown := by
  have hBridge1 : q11EdgeS002G017082P00AtanRatio = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hInt2 : 0 < (673172999475466636239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87571705427 : Int) * 673172999475466636239 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173242525111728830947 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((87571705427 : Int)+1) * 673172999475466636239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499930474363737805291 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P00AtanRatio) = N3.frac (87571705427) 1099511627776 := root129_rdn_cert (87571705427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87571705427 : Int) * 1099511627776 = (87571705427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P00AtanRatio) = q11EdgeS002G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P00AtanUp_exact : rup q11EdgeS002G017082P00AtanRatio = q11EdgeS002G017082P00AtanUp := by
  have hBridge1 : q11EdgeS002G017082P00AtanRatio = N3.frac (53615538137500000000) (673172999475466636239) := rfl
  have hInt2 : 0 < (673172999475466636239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87571705428 : Int)-1) * 673172999475466636239 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173242525111728830946 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (87571705428 : Int) * 673172999475466636239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499930474363737805292 rfl
  have hBridge5 : (rup q11EdgeS002G017082P00AtanRatio) = N3.frac (87571705428) 1099511627776 := root129_rup_cert (87571705428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P00AtanUp = N3.frac (21892926357) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87571705428 : Int) * 274877906944 = (21892926357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P00AtanRatio) = q11EdgeS002G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P00AtanH0 : Rat := ((8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G017082P00AtanH1 : Rat := ((2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G017082P00AtanH2 : Rat := ((1218904301739160812591766823576843813567454528258199944497938460699541392413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G017082P00AtanH3 : Rat := ((143978499030942830291389398714064428211625478321199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G017082P00AtanH4 : Rat := ((13229164783438381570496975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P00AtanP1 : Rat := ((7668803591393261252329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082P00AtanP2 : Rat := ((58810548523366181889278239039461373407924241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082P00AtanP3 : Rat := ((451006545727798233042910530352402530599067724992772016588016807289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082P00AtanP4 : Rat := ((3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082P00AtanP5 : Rat := ((26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082P00AtanP6 : Rat := ((203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082P00AtanH6_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 6 0 = q11EdgeS002G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P00AtanH5_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 5 1 = q11EdgeS002G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7668803591393261252329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH6)) = q11EdgeS002G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 5 0 q11EdgeS002G017082P00AtanH6 q11EdgeS002G017082P00AtanH5 q11EdgeS002G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ea53015d8e03e15 : q11EdgeS002G017082P00AtanH4 = N3.frac (13229164783438381570496975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanH4_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 4 2 = q11EdgeS002G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH4 = N3.frac (13229164783438381570496975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ea53015d8e03e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7668803591393261252329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7668803591393261252329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH5) = N3.frac (-7668803591393261252329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7668803591393261252329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229164783438381570496975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH5)) = N3.frac (13229164783438381570496975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229164783438381570496975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229164783438381570496975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH5)) = q11EdgeS002G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 4 1 q11EdgeS002G017082P00AtanH5 q11EdgeS002G017082P00AtanH4 q11EdgeS002G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c500437befe8e7b2 : q11EdgeS002G017082P00AtanH3 = N3.frac (143978499030942830291389398714064428211625478321199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanH3_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 3 3 = q11EdgeS002G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH3 = N3.frac (143978499030942830291389398714064428211625478321199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c500437befe8e7b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH4 = N3.frac (13229164783438381570496975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ea53015d8e03e15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7668803591393261252329 : Int) * (13229164783438381570496975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101451866402365515825057103549655819187406204775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH4) = N3.frac (-101451866402365515825057103549655819187406204775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101451866402365515825057103549655819187406204775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143978499030942830291389398714064428211625478321199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH4)) = N3.frac (143978499030942830291389398714064428211625478321199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143978499030942830291389398714064428211625478321199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143978499030942830291389398714064428211625478321199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH4)) = q11EdgeS002G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 3 2 q11EdgeS002G017082P00AtanH4 q11EdgeS002G017082P00AtanH3 q11EdgeS002G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a68b52d2db7c449 : q11EdgeS002G017082P00AtanH2 = N3.frac (1218904301739160812591766823576843813567454528258199944497938460699541392413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanH2_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 2 4 = q11EdgeS002G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH2 = N3.frac (1218904301739160812591766823576843813567454528258199944497938460699541392413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a68b52d2db7c449
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH3 = N3.frac (143978499030942830291389398714064428211625478321199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c500437befe8e7b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7668803591393261252329 : Int) * (143978499030942830291389398714064428211625478321199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1104142830451905561891668887599743580198362455320798696066927359248822471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH3) = N3.frac (-1104142830451905561891668887599743580198362455320798696066927359248822471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1104142830451905561891668887599743580198362455320798696066927359248822471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218904301739160812591766823576843813567454528258199944497938460699541392413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH3)) = N3.frac (1218904301739160812591766823576843813567454528258199944497938460699541392413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218904301739160812591766823576843813567454528258199944497938460699541392413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218904301739160812591766823576843813567454528258199944497938460699541392413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH3)) = q11EdgeS002G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 2 3 q11EdgeS002G017082P00AtanH3 q11EdgeS002G017082P00AtanH2 q11EdgeS002G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bca17755507ba9c5 : q11EdgeS002G017082P00AtanH1 = N3.frac (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanH1_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 1 5 = q11EdgeS002G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH1 = N3.frac (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bca17755507ba9c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH2 = N3.frac (1218904301739160812591766823576843813567454528258199944497938460699541392413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a68b52d2db7c449
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7668803591393261252329 : Int) * (1218904301739160812591766823576843813567454528258199944497938460699541392413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9347537686741971817101367107542122795206813808324468078461372788746192974403430752459308799179877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH2) = N3.frac (-9347537686741971817101367107542122795206813808324468078461372788746192974403430752459308799179877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9347537686741971817101367107542122795206813808324468078461372788746192974403430752459308799179877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH2)) = N3.frac (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH2)) = q11EdgeS002G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 1 4 q11EdgeS002G017082P00AtanH2 q11EdgeS002G017082P00AtanH1 q11EdgeS002G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc8a4196b7f3ac43 : q11EdgeS002G017082P00AtanH0 = N3.frac (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanH0_exact : hsum (-q11EdgeS002G017082P00AtanDown ^ 2) 0 6 = q11EdgeS002G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge8 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (-7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P00AtanH0 = N3.frac (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc8a4196b7f3ac43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P00AtanH1 = N3.frac (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bca17755507ba9c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7668803591393261252329 : Int) * (2457717488801909173349148703518290569570916909513609481210371684245917590302236404524061901612565403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18847752704754108413752916909651460424418532602587359936889869837439649706849967825913041991045277077890836827946198573587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH1) = N3.frac (-18847752704754108413752916909651460424418532602587359936889869837439649706849967825913041991045277077890836827946198573587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18847752704754108413752916909651460424418532602587359936889869837439649706849967825913041991045277077890836827946198573587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH1)) = N3.frac (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P00AtanDown ^ 2)) * q11EdgeS002G017082P00AtanH1)) = q11EdgeS002G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P00AtanDown ^ 2) 0 5 q11EdgeS002G017082P00AtanH1 q11EdgeS002G017082P00AtanH0 q11EdgeS002G017082P00AtanH1_exact hBridge33
theorem q11EdgeS002G017082P00AtanP0_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b9ec28b7dabd0a3 : q11EdgeS002G017082P00AtanP1 = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP1_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP1 = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9ec28b7dabd0a3
  have hBridge2 : q11EdgeS002G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP0 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7668803591393261252329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7668803591393261252329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP0 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 0 q11EdgeS002G017082P00AtanP0 q11EdgeS002G017082P00AtanP1 q11EdgeS002G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb3d72f2e278bfde : q11EdgeS002G017082P00AtanP2 = N3.frac (58810548523366181889278239039461373407924241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP2_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP2 = N3.frac (58810548523366181889278239039461373407924241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb3d72f2e278bfde
  have hBridge2 : q11EdgeS002G017082P00AtanP1 = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9ec28b7dabd0a3
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7668803591393261252329 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58810548523366181889278239039461373407924241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP1 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (58810548523366181889278239039461373407924241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58810548523366181889278239039461373407924241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58810548523366181889278239039461373407924241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP1 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 1 q11EdgeS002G017082P00AtanP1 q11EdgeS002G017082P00AtanP2 q11EdgeS002G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b05e60fcd9dbdc1e : q11EdgeS002G017082P00AtanP3 = N3.frac (451006545727798233042910530352402530599067724992772016588016807289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP3_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP3 = N3.frac (451006545727798233042910530352402530599067724992772016588016807289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b05e60fcd9dbdc1e
  have hBridge2 : q11EdgeS002G017082P00AtanP2 = N3.frac (58810548523366181889278239039461373407924241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb3d72f2e278bfde
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58810548523366181889278239039461373407924241 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (451006545727798233042910530352402530599067724992772016588016807289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP2 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (451006545727798233042910530352402530599067724992772016588016807289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451006545727798233042910530352402530599067724992772016588016807289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (451006545727798233042910530352402530599067724992772016588016807289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP2 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 2 q11EdgeS002G017082P00AtanP2 q11EdgeS002G017082P00AtanP3 q11EdgeS002G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15536286a2a0a1cb : q11EdgeS002G017082P00AtanP4 = N3.frac (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP4_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP4 = N3.frac (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15536286a2a0a1cb
  have hBridge2 : q11EdgeS002G017082P00AtanP3 = N3.frac (451006545727798233042910530352402530599067724992772016588016807289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b05e60fcd9dbdc1e
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (451006545727798233042910530352402530599067724992772016588016807289 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP3 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP3 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 3 q11EdgeS002G017082P00AtanP3 q11EdgeS002G017082P00AtanP4 q11EdgeS002G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b1e045e63076d34 : q11EdgeS002G017082P00AtanP5 = N3.frac (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP5_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP5 = N3.frac (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b1e045e63076d34
  have hBridge2 : q11EdgeS002G017082P00AtanP4 = N3.frac (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15536286a2a0a1cb
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3458680617619208197064417470132507405697105335554068605985037355022828426087972395426081 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP4 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP4 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 4 q11EdgeS002G017082P00AtanP4 q11EdgeS002G017082P00AtanP5 q11EdgeS002G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3f3e07fc0e3fdba : q11EdgeS002G017082P00AtanP6 = N3.frac (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanP6_exact : (q11EdgeS002G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P00AtanP6 = N3.frac (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3f3e07fc0e3fdba
  have hBridge2 : q11EdgeS002G017082P00AtanP5 = N3.frac (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b1e045e63076d34
  have hBridge3 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87571705427 : Int) * (87571705427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7668803591393261252329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P00AtanDown ^ 2) = (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanDown) := pow_two q11EdgeS002G017082P00AtanDown
  have hBridge10 : (q11EdgeS002G017082P00AtanDown ^ 2) = N3.frac (7668803591393261252329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26523942341880446763315209351298243074433231071539611813748639349549067575832444073179457986406513605608592649 : Int) * (7668803591393261252329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P00AtanP5 * (q11EdgeS002G017082P00AtanDown ^ 2)) = N3.frac (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P00AtanP5 * (q11EdgeS002G017082P00AtanDown ^ 2)) = q11EdgeS002G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P00AtanDown ^ 2) 5 q11EdgeS002G017082P00AtanP5 q11EdgeS002G017082P00AtanP6 q11EdgeS002G017082P00AtanP5_exact hBridge19
def q11EdgeS002G017082P00AtanSeries : QI := ⟨((12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Rat) / (45045 * 2 ^ 520)), ((12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G017082P00AtanShifted : QI := ⟨((12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Rat) / (45045 * 2 ^ 520)), ((12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G017082P00AtanPositive : QI := ⟨((4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G017082P00AtanValue : QI := ⟨((1639721589107 : Rat) / 1099511627776), ((1639721589109 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_768d47a8b9198228 : q11EdgeS002G017082P00AtanSeries.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01631d3a92164738 : q11EdgeS002G017082P00AtanSeries.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanSeries_exact : atser q11EdgeS002G017082P00AtanRatio = q11EdgeS002G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P00AtanRatio q11EdgeS002G017082P00AtanDown q11EdgeS002G017082P00AtanUp q11EdgeS002G017082P00AtanH0 q11EdgeS002G017082P00AtanP6 q11EdgeS002G017082P00AtanSeries
    q11EdgeS002G017082P00AtanDown_exact q11EdgeS002G017082P00AtanUp_exact q11EdgeS002G017082P00AtanH0_exact q11EdgeS002G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00AtanDown = N3.frac (87571705427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P00AtanUp = N3.frac (21892926357) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082P00AtanH0 = N3.frac (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc8a4196b7f3ac43
  have hBridge7 : q11EdgeS002G017082P00AtanP6 = N3.frac (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3f3e07fc0e3fdba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87571705427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87571705427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87571705427 : Int) * (8928648074866384154744007014080784684128012039550672112021344800575904360581504771565808107124632308847513654057623865974253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (781896939073549635583862566830704317539471512686640931633797152412431156618968326279955873102326760526081351574494620474662212082371031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) = N3.frac (781896939073549635583862566830704317539471512686640931633797152412431156618968326279955873102326760526081351574494620474662212082371031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87571705427 : Int) * (203406904289320558613266098097092100886468801504584816589109090947191106666868946219011409324475308092973199246131814902348963529521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) = N3.frac (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat)) = N3.frac (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((781896939073549635583862566830704317539471512686640931633797152412431156618968326279955873102326760526081351574494620474662212082371031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) - ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat))) = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((781896939073549635583862566830704317539471512686640931633797152412431156618968326279955873102326760526081351574494620474662212082371031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17812689504242362740856026356924234704118411455585235948278284208795172006105183178705172564515072741652918132988033763841392204565979230410467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12288320173007651663413768836030640715002157584180372417506107730763164178118958778796282112135078582158141467567695415962774472437729607743833535437038281705083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) + ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat))) = N3.frac (12288320173007651663413768836030640715002157584180372417506107730763164178118958778796282112135078582158141467567695415962774472437729607743833535437038281705083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21892926357 : Int) * 1099511627776 - (87571705427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082P00AtanUp - q11EdgeS002G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12288320173007651663413768836030640715002157584180372417506107730763164178118958778796282112135078582158141467567695415962774472437729607743833535437038281705083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) + ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P00AtanUp - q11EdgeS002G017082P00AtanDown)) = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P00AtanSeries.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_768d47a8b9198228
  have hBridge52 : q11EdgeS002G017082P00AtanSeries.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01631d3a92164738
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) - ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat))) = q11EdgeS002G017082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanH0) + ((q11EdgeS002G017082P00AtanDown * q11EdgeS002G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P00AtanUp - q11EdgeS002G017082P00AtanDown)) = q11EdgeS002G017082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c249ee9ec7ccae4e : q11EdgeS002G017082P00AtanShifted.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6efd89f7d5873c78 : q11EdgeS002G017082P00AtanShifted.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanShifted_exact : atanS q11EdgeS002G017082P00AtanReduced = q11EdgeS002G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P00AtanReduced q11EdgeS002G017082P00AtanRatio q11EdgeS002G017082P00AtanIndex q11EdgeS002G017082P00AtanSeries q11EdgeS002G017082P00AtanShifted
    q11EdgeS002G017082P00AtanIndex_exact q11EdgeS002G017082P00AtanRatio_exact q11EdgeS002G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00AtanSeries.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_768d47a8b9198228
  have hBridge5 : q11EdgeS002G017082P00AtanSeries.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01631d3a92164738
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P00AtanSeries.lo) = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P00AtanSeries.hi) = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P00AtanShifted.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c249ee9ec7ccae4e
  have hBridge17 : q11EdgeS002G017082P00AtanShifted.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6efd89f7d5873c78
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P00AtanSeries.lo) = q11EdgeS002G017082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P00AtanSeries.hi) = q11EdgeS002G017082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d82f704f9da85ef2 : q11EdgeS002G017082P00AtanPositive.lo = N3.frac (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bd309f84d05d200 : q11EdgeS002G017082P00AtanPositive.hi = N3.frac (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P00AtanPositive_exact : atanP q11EdgeS002G017082P00AtanMagnitude = q11EdgeS002G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P00AtanMagnitude q11EdgeS002G017082P00AtanReduced q11EdgeS002G017082P00AtanShifted q11EdgeS002G017082P00AtanPositive
    q11EdgeS002G017082P00AtanReduced_exact q11EdgeS002G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00AtanMagnitude = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (673172999475466636239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619557461337966636238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P00AtanShifted.lo = N3.frac (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c249ee9ec7ccae4e
  have hBridge24 : q11EdgeS002G017082P00AtanShifted.hi = N3.frac (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6efd89f7d5873c78
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12288320173148270826862752706093224762218190760422818020842451356253614903365283648771418454493397770570636463408589820075138233766055061808307076248660122683003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P00AtanShifted.hi) = N3.frac (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12288320173007528221475504436456846582739504099233872876914720525078042609609391828254279803215650155312269378113595761240112865363746186895855893200971537168773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P00AtanShifted.lo) = N3.frac (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P00AtanPositive.lo = N3.frac (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82f704f9da85ef2
  have hBridge46 : q11EdgeS002G017082P00AtanPositive.hi = N3.frac (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bd309f84d05d200
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P00AtanShifted.hi) = q11EdgeS002G017082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P00AtanShifted.lo) = q11EdgeS002G017082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P00AtanValue_exact : atanI q11EdgeS002G017082P00AtanArgument = q11EdgeS002G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P00AtanArgument q11EdgeS002G017082P00AtanMagnitude q11EdgeS002G017082P00AtanPositive q11EdgeS002G017082P00AtanValue
    q11EdgeS002G017082P00AtanMagnitude_exact q11EdgeS002G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00AtanArgument = N3.frac (673172999475466636239) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (673172999475466636239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673172999475466636239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P00AtanPositive.lo = N3.frac (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82f704f9da85ef2
  have hBridge10 : q11EdgeS002G017082P00AtanPositive.hi = N3.frac (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bd309f84d05d200
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1639721589107 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185956945404580214314718921619928114366137899856022185287873254502509970772445309558332152612323522148370624730998340994444441736482642722564645879450056640112748749737951232 rfl
  have hInt13 : (4397893488873933209639942222847607722502025197269287494712733098096409743257493849794116925194934330447278975135167279113156640329990107630304057537342478065852841032610843057 : Int) * 1099511627776 < ((1639721589107 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2763040653249053996380163676252055961865834919424174883557623939015296966408525996936005873564083533028863188999520526977759384685705507879179024625818781759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P00AtanPositive.lo) = N3.frac (1639721589107) 1099511627776 := root129_rdn_cert (1639721589107 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1639721589109 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188545726694016585280396527344867493288556171981951332570300709974146246867075476816077484260761980020791708565845680537585129384256033986662358616877033145878453218101428223 rfl
  have hInt17 : (4397893488876617661814325582683000416326928417730665564353989146564293049268146884706506120313230308181425452506935889302735767627751681670491065115644988824549845212773905999 : Int) * 1099511627776 ≤ (1639721589109 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2760451871959617625414486070527116582943416647298245736275196483543660690313895829678260541915645075156442105164673187434618697037932116615081311888391805254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G017082P00AtanPositive.hi) = N3.frac (1639721589109) 1099511627776 := root129_rup_cert (1639721589109 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P00AtanValue.lo = N3.frac (1639721589107) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P00AtanValue.hi = N3.frac (1639721589109) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639721589107 : Int) * 1099511627776 = (1639721589107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P00AtanPositive.lo) = q11EdgeS002G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639721589109 : Int) * 1099511627776 = (1639721589109 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P00AtanPositive.hi) = q11EdgeS002G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P00 : EV := ⟨⟨((-273827601705 : Rat) / 1099511627776), ((-136913800851 : Rat) / 549755813888)⟩, ⟨((841084732015 : Rat) / 1099511627776), ((52567795751 : Rat) / 68719476736)⟩, ⟨((1639721589107 : Rat) / 1099511627776), ((1639721589109 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P00AtU_exact : edge q11EdgeS002G017082P00U q11EdgeS002G017082Y = q11EdgeS002G017082P00 := by
  refine q11Edge082_exact q11EdgeS002G017082P00U q11EdgeS002G017082Y q11EdgeS002G017082P00LogArgument q11EdgeS002G017082P00AtanArgument q11EdgeS002G017082P00LogValue q11EdgeS002G017082P00AtanValue q11EdgeS002G017082P00
    q11EdgeS002G017082P00LogArgument_exact q11EdgeS002G017082P00AtanArgument_exact q11EdgeS002G017082P00LogValue_exact q11EdgeS002G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P00U = N3.frac (673172999475466636239) (314254124249208805000) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (314254124249208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314254124249208804999 rfl
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (673172999475466636239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673172999475466636239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P00LogValue.lo = N3.frac (841084732015) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G017082P00LogValue.hi = N3.frac (52567795751) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (841084732015 : Int) * (1099511627776 : Int) = (841084732015 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) = N3.frac (841084732015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (52567795751 : Int) * (68719476736 : Int) = (52567795751 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) = N3.frac (52567795751) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P00AtanValue.lo = N3.frac (1639721589107) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P00AtanValue.hi = N3.frac (1639721589109) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((841084732015 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258426895761 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-258426895761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673172999475466636239 : Int) * (-258426895761 : Int) * (345526063688568927065661767680000 : Int) = (-173966008564566124080169358082879 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-173966008564566124080169358082879) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1639721589107 : Int) * (2159537898053555794160386048 : Int) = (549465971222802894176328125 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.lo) = N3.frac (549465971222802894176328125) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-173966008564566124080169358082879 : Int) * 2159537898053555794160386048 + (549465971222802894176328125 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-86051453168917661011956858082879 : Int) * 345526063688568927065661767680000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.lo)) = N3.frac (-86051453168917661011956858082879) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((52567795751 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16151680985 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-16151680985) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673172999475466636239 : Int) * (-16151680985 : Int) * (4319075796107111588320772096000 : Int) = (-2174575107048661888508673643083 : Int) * 314254124249208805000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2174575107048661888508673643083) (4319075796107111588320772096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1639721589109 : Int) * (2159537898053555794160386048 : Int) = (549465971223473088403046875 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.hi) = N3.frac (549465971223473088403046875) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2174575107048661888508673643083 : Int) * 2159537898053555794160386048 + (549465971223473088403046875 : Int) * 4319075796107111588320772096000) * (4319075796107111588320772096000 : Int) = (-1075643164601715711702579893083 : Int) * 4319075796107111588320772096000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.hi)) = N3.frac (-1075643164601715711702579893083) (4319075796107111588320772096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-273827601705 : Int) * 345526063688568927065661767680000 ≤ (-86051453168917661011956858082879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163024374603968472732369887952896 rfl
  have hInt80 : (-86051453168917661011956858082879 : Int) * 1099511627776 < ((-273827601705 : Int)+1) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182501689084600454333291879727103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.lo))) = N3.frac (-273827601705) 1099511627776 := root129_rdn_cert (-273827601705 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4319075796107111588320772096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-273827601702 : Int)-1) * 4319075796107111588320772096000 < (-1075643164601715711702579893083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4125445035978137482547106414591 rfl
  have hInt84 : (-1075643164601715711702579893083 : Int) * 1099511627776 ≤ (-273827601702 : Int) * 4319075796107111588320772096000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193630760128974105773665681408 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.hi))) = N3.frac (-273827601702) 1099511627776 := root129_rup_cert (-273827601702 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P00.g.lo = N3.frac (-273827601705) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-273827601705 : Int) * 1099511627776 = (-273827601705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.lo))) = q11EdgeS002G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P00.g.hi = N3.frac (-136913800851) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-273827601702 : Int) * 549755813888 = (-136913800851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P00AtanValue.hi))) = q11EdgeS002G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P00.l.lo = N3.frac (841084732015) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (841084732015 : Int) * 1099511627776 = (841084732015 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.lo) = q11EdgeS002G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P00.l.hi = N3.frac (52567795751) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (52567795751 : Int) * 68719476736 = (52567795751 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P00LogValue.hi) = q11EdgeS002G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P00.a.lo = N3.frac (1639721589107) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639721589107 : Int) * 1099511627776 = (1639721589107 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P00AtanValue.lo = q11EdgeS002G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P00.a.hi = N3.frac (1639721589109) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639721589109 : Int) * 1099511627776 = (1639721589109 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P00AtanValue.hi = q11EdgeS002G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P00_exact : edge (q11EdgeS002G017082X - pinnedEdge 0) q11EdgeS002G017082Y = q11EdgeS002G017082P00 := by
  rw [q11EdgeS002G017082P00U_exact]
  exact q11EdgeS002G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
