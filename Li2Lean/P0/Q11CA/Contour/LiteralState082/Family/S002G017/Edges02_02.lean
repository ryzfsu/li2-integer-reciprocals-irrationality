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
def q11EdgeS002G017082P02U : Rat := ((594609468413164434989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082P02LogArgument : Rat := ((356435045856359710910270852043779607430121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082P02AtanArgument : Rat := ((594609468413164434989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082P02U_exact : q11EdgeS002G017082X - pinnedEdge 2 = q11EdgeS002G017082P02U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (16 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (594609468413164434989 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 2) = N3.frac (594609468413164434989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P02U = N3.frac (594609468413164434989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (594609468413164434989 : Int) * 314254124249208805000 = (594609468413164434989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 2) = q11EdgeS002G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P02LogArgument_exact : q11EdgeS002G017082P02U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P02LogArgument := by
  have hBridge1 : q11EdgeS002G017082P02U = N3.frac (594609468413164434989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594609468413164434989 : Int) * (594609468413164434989 : Int) * (98755654607637165478828668489528025000000 : Int) = (353560419926585993941364602043779607430121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082P02U * q11EdgeS002G017082P02U) = N3.frac (353560419926585993941364602043779607430121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02U ^ 2) = (q11EdgeS002G017082P02U * q11EdgeS002G017082P02U) := pow_two q11EdgeS002G017082P02U
  have hBridge8 : (q11EdgeS002G017082P02U ^ 2) = N3.frac (353560419926585993941364602043779607430121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((353560419926585993941364602043779607430121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P02U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P02LogArgument = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 = (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P02U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P02AtanArgument_exact : q11EdgeS002G017082P02U / q11EdgeS002G017082Y = q11EdgeS002G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P02U = N3.frac (594609468413164434989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (594609468413164434989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (594609468413164434989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P02U / q11EdgeS002G017082Y) = N3.frac (594609468413164434989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P02AtanArgument = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (594609468413164434989 : Int) * 53615538137500000000 = (594609468413164434989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P02U / q11EdgeS002G017082Y) = q11EdgeS002G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P02LogK : Int := 2
def q11EdgeS002G017082P02LogDown : Rat := ((496053212121 : Rat) / 549755813888)
def q11EdgeS002G017082P02LogUp : Rat := ((992106424243 : Rat) / 1099511627776)
def q11EdgeS002G017082P02LogY : Rat := ((-53702601767 : Rat) / 1045809026009)
theorem q11EdgeS002G017082P02LogK_exact : logRed q11EdgeS002G017082P02LogArgument = q11EdgeS002G017082P02LogK := by
  have hBridge1 : q11EdgeS002G017082P02LogArgument = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44934157593950531465820589831625136216281 : Int) * 356435045856359710910270852043779607430121 + (-162179154056035820972658648083168476021602 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P02LogArgument.num = (356435045856359710910270852043779607430121 : Int) ∧ q11EdgeS002G017082P02LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (44934157593950531465820589831625136216281) (-162179154056035820972658648083168476021602) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 356435045856359710910270852043779607430121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (356435045856359710910270852043779607430121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 356435045856359710910270852043779607430121 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (356435045856359710910270852043779607430121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P02LogArgument / pow2z (2 : Int)) = N3.frac (356435045856359710910270852043779607430121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (356435045856359710910270852043779607430121 : Int) * 3 ≤ (4 : Int) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510785336153115514930446139701109577709637 rfl
  have hBridge42 : (q11EdgeS002G017082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (395022618430548661915314673958112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395022618430548661915314673958112099999999 rfl
  have hInt45 : (2 : Int) * 395022618430548661915314673958112100000000 ≤ (356435045856359710910270852043779607430121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279259900707981808900183208215114622290363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 356435045856359710910270852043779607430121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G017082P02LogDown_exact : rdn (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK) = q11EdgeS002G017082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogArgument = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356435045856359710910270852043779607430121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK) = N3.frac (356435045856359710910270852043779607430121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992106424242 : Int) * 395022618430548661915314673958112100000000 ≤ (356435045856359710910270852043779607430121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95670633756083008887900160893076682640896 rfl
  have hInt18 : (356435045856359710910270852043779607430121 : Int) * 1099511627776 < ((992106424242 : Int)+1) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299351984674465653027414513065035417359103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK)) = N3.frac (992106424242) 1099511627776 := root129_rdn_cert (992106424242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P02LogDown = N3.frac (496053212121) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992106424242 : Int) * 549755813888 = (496053212121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK)) = q11EdgeS002G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P02LogUp_exact : rup (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK) = q11EdgeS002G017082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogArgument = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356435045856359710910270852043779607430121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (356435045856359710910270852043779607430121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK) = N3.frac (356435045856359710910270852043779607430121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992106424243 : Int)-1) * 395022618430548661915314673958112100000000 < (356435045856359710910270852043779607430121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95670633756083008887900160893076682640895 rfl
  have hInt18 : (356435045856359710910270852043779607430121 : Int) * 1099511627776 ≤ (992106424243 : Int) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299351984674465653027414513065035417359104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK)) = N3.frac (992106424243) 1099511627776 := root129_rup_cert (992106424243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P02LogUp = N3.frac (992106424243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992106424243 : Int) * 1099511627776 = (992106424243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P02LogArgument / pow2z q11EdgeS002G017082P02LogK)) = q11EdgeS002G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P02LogY_exact : logCoordinate q11EdgeS002G017082P02LogDown = q11EdgeS002G017082P02LogY := by
  have hBridge1 : q11EdgeS002G017082P02LogDown = N3.frac (496053212121) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((496053212121 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53702601767 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P02LogDown - (1 : Rat)) = N3.frac (-53702601767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((496053212121 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045809026009 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P02LogDown + (1 : Rat)) = N3.frac (1045809026009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53702601767 : Int) * 549755813888 * (1045809026009 : Int) = (-53702601767 : Int) * 549755813888 * (1045809026009 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P02LogDown - (1 : Rat)) / (q11EdgeS002G017082P02LogDown + (1 : Rat))) = N3.frac (-53702601767) (1045809026009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P02LogDown = ((q11EdgeS002G017082P02LogDown - (1 : Rat)) / (q11EdgeS002G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P02LogDown = N3.frac (-53702601767) (1045809026009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt23 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53702601767 : Int) * 1045809026009 = (-53702601767 : Int) * 1045809026009 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P02LogDown = q11EdgeS002G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P02LogH0 : Rat := ((5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508 : Rat) / 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465)
def q11EdgeS002G017082P02LogH1 : Rat := ((1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187 : Rat) / 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265)
def q11EdgeS002G017082P02LogH2 : Rat := ((908377642996715375676916429467854444060145129581979413546759465230618101088 : Rat) / 4533332287527337887434935681028466494818255409917514456612090921387677903065)
def q11EdgeS002G017082P02LogH3 : Rat := ((118668767398437216237275373037443259895020250723855 : Rat) / 828977565806862823077694571820887458112317485034773)
def q11EdgeS002G017082P02LogH4 : Rat := ((12056837432629730546849492 : Rat) / 108277935369307430608340019)
def q11EdgeS002G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P02LogP1 : Rat := ((2883969436544991522289 : Rat) / 1093716518881893238468081)
def q11EdgeS002G017082P02LogP2 : Rat := ((8317279710925635882618193277374881583799521 : Rat) / 1196215823675126728827842094979635581691655822561)
def q11EdgeS002G017082P02LogP3 : Rat := ((23986780481505296085296529234433240071000454051526168270379023569 : Rat) / 1308321006501396215709938147482962913367461878764073436251685691598175441)
def q11EdgeS002G017082P02LogP4 : Rat := ((69177141789775229191553283032727371004657742689160970342717532197912671285882719829441 : Rat) / 1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721)
def q11EdgeS002G017082P02LogP5 : Rat := ((199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449 : Rat) / 1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401)
def q11EdgeS002G017082P02LogP6 : Rat := ((575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761 : Rat) / 1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481)
theorem q11EdgeS002G017082P02LogH6_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 6 0 = q11EdgeS002G017082P02LogH6 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P02LogH5_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 5 1 = q11EdgeS002G017082P02LogH5 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1093716518881893238468081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH6)) = q11EdgeS002G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 5 0 q11EdgeS002G017082P02LogH6 q11EdgeS002G017082P02LogH5 q11EdgeS002G017082P02LogH6_exact hBridge32
theorem q11EdgeS002G017082P02LogH4_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 4 2 = q11EdgeS002G017082P02LogH4 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH4 = N3.frac (12056837432629730546849492) (108277935369307430608340019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12030881707700825623148891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (1 : Int) * (12030881707700825623148891 : Int) = (2883969436544991522289 : Int) * 1093716518881893238468081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH5) = N3.frac (2883969436544991522289) (12030881707700825623148891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12030881707700825623148891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108277935369307430608340019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12030881707700825623148891 + (2883969436544991522289 : Int) * 9) * (108277935369307430608340019 : Int) = (12056837432629730546849492 : Int) * 9 * 12030881707700825623148891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH5)) = N3.frac (12056837432629730546849492) (108277935369307430608340019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108277935369307430608340019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108277935369307430608340019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12056837432629730546849492 : Int) * 108277935369307430608340019 = (12056837432629730546849492 : Int) * 108277935369307430608340019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH5)) = q11EdgeS002G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 4 1 q11EdgeS002G017082P02LogH5 q11EdgeS002G017082P02LogH4 q11EdgeS002G017082P02LogH5_exact hBridge32
theorem q11EdgeS002G017082P02LogH3_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 3 3 = q11EdgeS002G017082P02LogH3 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH3 = N3.frac (118668767398437216237275373037443259895020250723855) (828977565806862823077694571820887458112317485034773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH4 = N3.frac (12056837432629730546849492) (108277935369307430608340019) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108277935369307430608340019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118425366543837546153956367402983922587473926433539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (12056837432629730546849492 : Int) * (118425366543837546153956367402983922587473926433539 : Int) = (34771550657095726188429376351333901078046327188 : Int) * 1093716518881893238468081 * 108277935369307430608340019 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH4) = N3.frac (34771550657095726188429376351333901078046327188) (118425366543837546153956367402983922587473926433539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118425366543837546153956367402983922587473926433539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (828977565806862823077694571820887458112317485034773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118425366543837546153956367402983922587473926433539 + (34771550657095726188429376351333901078046327188 : Int) * 7) * (828977565806862823077694571820887458112317485034773 : Int) = (118668767398437216237275373037443259895020250723855 : Int) * 7 * 118425366543837546153956367402983922587473926433539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH4)) = N3.frac (118668767398437216237275373037443259895020250723855) (828977565806862823077694571820887458112317485034773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (828977565806862823077694571820887458112317485034773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (828977565806862823077694571820887458112317485034773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118668767398437216237275373037443259895020250723855 : Int) * 828977565806862823077694571820887458112317485034773 = (118668767398437216237275373037443259895020250723855 : Int) * 828977565806862823077694571820887458112317485034773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH4)) = q11EdgeS002G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 3 2 q11EdgeS002G017082P02LogH4 q11EdgeS002G017082P02LogH3 q11EdgeS002G017082P02LogH4_exact hBridge32
theorem q11EdgeS002G017082P02LogH2_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 2 4 = q11EdgeS002G017082P02LogH2 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH2 = N3.frac (908377642996715375676916429467854444060145129581979413546759465230618101088) (4533332287527337887434935681028466494818255409917514456612090921387677903065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH3 = N3.frac (118668767398437216237275373037443259895020250723855) (828977565806862823077694571820887458112317485034773) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (828977565806862823077694571820887458112317485034773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906666457505467577486987136205693298963651081983502891322418184277535580613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (118668767398437216237275373037443259895020250723855 : Int) * (906666457505467577486987136205693298963651081983502891322418184277535580613 : Int) = (342237098249559637985858652432229019298809519695304444868256190616504095 : Int) * 1093716518881893238468081 * 828977565806862823077694571820887458112317485034773 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH3) = N3.frac (342237098249559637985858652432229019298809519695304444868256190616504095) (906666457505467577486987136205693298963651081983502891322418184277535580613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906666457505467577486987136205693298963651081983502891322418184277535580613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4533332287527337887434935681028466494818255409917514456612090921387677903065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 906666457505467577486987136205693298963651081983502891322418184277535580613 + (342237098249559637985858652432229019298809519695304444868256190616504095 : Int) * 5) * (4533332287527337887434935681028466494818255409917514456612090921387677903065 : Int) = (908377642996715375676916429467854444060145129581979413546759465230618101088 : Int) * 5 * 906666457505467577486987136205693298963651081983502891322418184277535580613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH3)) = N3.frac (908377642996715375676916429467854444060145129581979413546759465230618101088) (4533332287527337887434935681028466494818255409917514456612090921387677903065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4533332287527337887434935681028466494818255409917514456612090921387677903065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4533332287527337887434935681028466494818255409917514456612090921387677903065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (908377642996715375676916429467854444060145129581979413546759465230618101088 : Int) * 4533332287527337887434935681028466494818255409917514456612090921387677903065 = (908377642996715375676916429467854444060145129581979413546759465230618101088 : Int) * 4533332287527337887434935681028466494818255409917514456612090921387677903065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH3)) = q11EdgeS002G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 2 3 q11EdgeS002G017082P02LogH3 q11EdgeS002G017082P02LogH2 q11EdgeS002G017082P02LogH3_exact hBridge32
theorem q11EdgeS002G017082P02LogH1_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 1 5 = q11EdgeS002G017082P02LogH1 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH1 = N3.frac (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187) (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH2 = N3.frac (908377642996715375676916429467854444060145129581979413546759465230618101088) (4533332287527337887434935681028466494818255409917514456612090921387677903065) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4533332287527337887434935681028466494818255409917514456612090921387677903065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (908377642996715375676916429467854444060145129581979413546759465230618101088 : Int) * (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) = (2619733359243304706313558485728557169899350791097700373095210781379515204565104471732347607150432 : Int) * 1093716518881893238468081 * 4533332287527337887434935681028466494818255409917514456612090921387677903065 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH2) = N3.frac (2619733359243304706313558485728557169899350791097700373095210781379515204565104471732347607150432) (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 + (2619733359243304706313558485728557169899350791097700373095210781379515204565104471732347607150432 : Int) * 3) * (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) = (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187 : Int) * 3 * 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH2)) = N3.frac (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187) (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187 : Int) * 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 = (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187 : Int) * 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH2)) = q11EdgeS002G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 1 4 q11EdgeS002G017082P02LogH2 q11EdgeS002G017082P02LogH1 q11EdgeS002G017082P02LogH2_exact hBridge32
theorem q11EdgeS002G017082P02LogH0_exact : hsum (q11EdgeS002G017082P02LogY ^ 2) 0 6 = q11EdgeS002G017082P02LogH0 := by
  have hBridge1 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt2 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge6 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge8 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P02LogH0 = N3.frac (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508) (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P02LogH1 = N3.frac (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187) (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265) := rfl
  have hInt19 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2883969436544991522289 : Int) * (1655346536175673276757717404537919164284782339314735596714640579722242935612638496964768559278673187 : Int) * (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) = (4773968817221259885557429559242291783363965668464268852366405731587318752350084002836379359062121801062561967955257165043 : Int) * 1093716518881893238468081 * 4958180408449289916154211538156571821344648965570913689024636106822590261224220177479108635014568265 := rfl
  have hBridge23 : ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH1) = N3.frac (4773968817221259885557429559242291783363965668464268852366405731587318752350084002836379359062121801062561967955257165043) (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 + (4773968817221259885557429559242291783363965668464268852366405731587318752350084002836379359062121801062561967955257165043 : Int) * 1) * (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) = (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508 : Int) * 1 * 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH1)) = N3.frac (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508) (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508 : Int) * 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 = (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508 : Int) * 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P02LogY ^ 2) * q11EdgeS002G017082P02LogH1)) = q11EdgeS002G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 0 5 q11EdgeS002G017082P02LogH1 q11EdgeS002G017082P02LogH0 q11EdgeS002G017082P02LogH1_exact hBridge32
theorem q11EdgeS002G017082P02LogP0_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P02LogP0 := by
  have hBridge1 : q11EdgeS002G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P02LogP1_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P02LogP1 := by
  have hBridge1 : q11EdgeS002G017082P02LogP1 = N3.frac (2883969436544991522289) (1093716518881893238468081) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2883969436544991522289 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP0 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2883969436544991522289 : Int) * 1093716518881893238468081 = (2883969436544991522289 : Int) * 1093716518881893238468081 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP0 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 0 q11EdgeS002G017082P02LogP0 q11EdgeS002G017082P02LogP1 q11EdgeS002G017082P02LogP0_exact hBridge19
theorem q11EdgeS002G017082P02LogP2_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P02LogP2 := by
  have hBridge1 : q11EdgeS002G017082P02LogP2 = N3.frac (8317279710925635882618193277374881583799521) (1196215823675126728827842094979635581691655822561) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP1 = N3.frac (2883969436544991522289) (1093716518881893238468081) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1196215823675126728827842094979635581691655822561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2883969436544991522289 : Int) * (2883969436544991522289 : Int) * (1196215823675126728827842094979635581691655822561 : Int) = (8317279710925635882618193277374881583799521 : Int) * 1093716518881893238468081 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP1 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (8317279710925635882618193277374881583799521) (1196215823675126728827842094979635581691655822561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1196215823675126728827842094979635581691655822561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1196215823675126728827842094979635581691655822561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8317279710925635882618193277374881583799521 : Int) * 1196215823675126728827842094979635581691655822561 = (8317279710925635882618193277374881583799521 : Int) * 1196215823675126728827842094979635581691655822561 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP1 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 1 q11EdgeS002G017082P02LogP1 q11EdgeS002G017082P02LogP2 q11EdgeS002G017082P02LogP1_exact hBridge19
theorem q11EdgeS002G017082P02LogP3_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P02LogP3 := by
  have hBridge1 : q11EdgeS002G017082P02LogP3 = N3.frac (23986780481505296085296529234433240071000454051526168270379023569) (1308321006501396215709938147482962913367461878764073436251685691598175441) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP2 = N3.frac (8317279710925635882618193277374881583799521) (1196215823675126728827842094979635581691655822561) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1196215823675126728827842094979635581691655822561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1308321006501396215709938147482962913367461878764073436251685691598175441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8317279710925635882618193277374881583799521 : Int) * (2883969436544991522289 : Int) * (1308321006501396215709938147482962913367461878764073436251685691598175441 : Int) = (23986780481505296085296529234433240071000454051526168270379023569 : Int) * 1196215823675126728827842094979635581691655822561 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP2 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (23986780481505296085296529234433240071000454051526168270379023569) (1308321006501396215709938147482962913367461878764073436251685691598175441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1308321006501396215709938147482962913367461878764073436251685691598175441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1308321006501396215709938147482962913367461878764073436251685691598175441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23986780481505296085296529234433240071000454051526168270379023569 : Int) * 1308321006501396215709938147482962913367461878764073436251685691598175441 = (23986780481505296085296529234433240071000454051526168270379023569 : Int) * 1308321006501396215709938147482962913367461878764073436251685691598175441 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP2 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 2 q11EdgeS002G017082P02LogP2 q11EdgeS002G017082P02LogP3 q11EdgeS002G017082P02LogP2_exact hBridge19
theorem q11EdgeS002G017082P02LogP4_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P02LogP4 := by
  have hBridge1 : q11EdgeS002G017082P02LogP4 = N3.frac (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441) (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP3 = N3.frac (23986780481505296085296529234433240071000454051526168270379023569) (1308321006501396215709938147482962913367461878764073436251685691598175441) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1308321006501396215709938147482962913367461878764073436251685691598175441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23986780481505296085296529234433240071000454051526168270379023569 : Int) * (2883969436544991522289 : Int) * (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 : Int) = (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441 : Int) * 1308321006501396215709938147482962913367461878764073436251685691598175441 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP3 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441) (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441 : Int) * 1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 = (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441 : Int) * 1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP3 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 3 q11EdgeS002G017082P02LogP3 q11EdgeS002G017082P02LogP4 q11EdgeS002G017082P02LogP3_exact hBridge19
theorem q11EdgeS002G017082P02LogP5_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P02LogP5 := by
  have hBridge1 : q11EdgeS002G017082P02LogP5 = N3.frac (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449) (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP4 = N3.frac (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441) (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69177141789775229191553283032727371004657742689160970342717532197912671285882719829441 : Int) * (2883969436544991522289 : Int) * (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 : Int) = (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449 : Int) * 1430932296810761880563986013898000525640591332055097745750255730684730234119544062764533516598721 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP4 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449) (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449 : Int) * 1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 = (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449 : Int) * 1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP4 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 4 q11EdgeS002G017082P02LogP4 q11EdgeS002G017082P02LogP5 q11EdgeS002G017082P02LogP4_exact hBridge19
theorem q11EdgeS002G017082P02LogP6_exact : (q11EdgeS002G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P02LogP6 := by
  have hBridge1 : q11EdgeS002G017082P02LogP6 = N3.frac (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761) (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481) := rfl
  have hBridge2 : q11EdgeS002G017082P02LogP5 = N3.frac (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449) (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401) := rfl
  have hBridge3 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hInt4 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge8 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge10 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge9.trans hBridge8
  have hInt11 : (1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199504762629251054109946257804091620198527308087637989450096105807368056903270381021034659560242737029910449 : Int) * (2883969436544991522289 : Int) * (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 : Int) = (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761 : Int) * 1565034290423538506200586747842241865865289093810556388734795972079924881020690684073221056980648334329136422331643924401 * 1093716518881893238468081 := rfl
  have hBridge15 : (q11EdgeS002G017082P02LogP5 * (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761) (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761 : Int) * 1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 = (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761 : Int) * 1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 := rfl
  have hBridge19 : (q11EdgeS002G017082P02LogP5 * (q11EdgeS002G017082P02LogY ^ 2)) = q11EdgeS002G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02LogY ^ 2) 5 q11EdgeS002G017082P02LogP5 q11EdgeS002G017082P02LogP6 q11EdgeS002G017082P02LogP5_exact hBridge19
def q11EdgeS002G017082P02LogPositive : QI := ⟨((176403358535 : Rat) / 137438953472), ((705613434141 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082P02LogPositive_exact : logPos q11EdgeS002G017082P02LogArgument q11EdgeS002G017082P02LogK = q11EdgeS002G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P02LogArgument q11EdgeS002G017082P02LogK q11EdgeS002G017082P02LogDown q11EdgeS002G017082P02LogUp q11EdgeS002G017082P02LogY q11EdgeS002G017082P02LogH0 q11EdgeS002G017082P02LogP6 q11EdgeS002G017082P02LogPositive
    q11EdgeS002G017082P02LogDown_exact q11EdgeS002G017082P02LogUp_exact q11EdgeS002G017082P02LogY_exact q11EdgeS002G017082P02LogH0_exact q11EdgeS002G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02LogDown = N3.frac (496053212121) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082P02LogUp = N3.frac (992106424243) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P02LogY = N3.frac (-53702601767) (1045809026009) := rfl
  have hBridge7 : q11EdgeS002G017082P02LogH0 = N3.frac (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508) (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465) := rfl
  have hBridge8 : q11EdgeS002G017082P02LogP6 = N3.frac (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761) (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (496053212121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496053212120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045809026009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045809026008 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53702601767 : Int) * 1 < (0 : Int) * 1045809026009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53702601766 rfl
  have hBridge16 : q11EdgeS002G017082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P02LogY) = N3.frac (53702601767) (1045809026009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53702601767) (1045809026009))
  have hInt18 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53702601767 : Int) * (5427617785134782183870590510832610357006590675722042155818434448988527031489043304316547341797008600251520265347101455214508 : Int) * (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) = (-291477196458579780040688892866372773599404637252676265077903547171424943123970761595529334004927187011181488846265559477130908684835636 : Int) * 1045809026009 * 5422843816317560923985033081273368065223226710053577886966068043256939712736693220313710962437946478450457703379146198049465 := rfl
  have hBridge22 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0) = N3.frac (-291477196458579780040688892866372773599404637252676265077903547171424943123970761595529334004927187011181488846265559477130908684835636) (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-291477196458579780040688892866372773599404637252676265077903547171424943123970761595529334004927187011181488846265559477130908684835636 : Int) * (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) = (-582954392917159560081377785732745547198809274505352530155807094342849886247941523191058668009854374022362977692531118954261817369671272 : Int) * 1 * 5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) = N3.frac (-582954392917159560081377785732745547198809274505352530155807094342849886247941523191058668009854374022362977692531118954261817369671272) (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1790115342514455957355011322697462653106701839780186592591937887535487254074578638220880149373246153485361605856135700448912628921530004240776673616225406329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53702601767 : Int) * (575365637867923443913088321208914229412903747160927389037186745703826778413048918032963731443623987578814709289323570125857497761 : Int) * (1790115342514455957355011322697462653106701839780186592591937887535487254074578638220880149373246153485361605856135700448912628921530004240776673616225406329 : Int) = (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 1045809026009 * 1711703856052826438935836727753619638923368082529702970692443192586535646653808682466846362091968152727086802252930564426622431772443320215544481 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) = N3.frac (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687) (1790115342514455957355011322697462653106701839780186592591937887535487254074578638220880149373246153485361605856135700448912628921530004240776673616225406329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045809026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53702601767 : Int) * (-53702601767 : Int) * (1093716518881893238468081 : Int) = (2883969436544991522289 : Int) * 1045809026009 * 1045809026009 := rfl
  have hBridge37 : (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) = N3.frac (2883969436544991522289) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P02LogY ^ 2) = (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogY) := pow_two q11EdgeS002G017082P02LogY
  have hBridge39 : (q11EdgeS002G017082P02LogY ^ 2) = N3.frac (2883969436544991522289) (1093716518881893238468081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1093716518881893238468081 - (2883969436544991522289 : Int) * 1) * (1093716518881893238468081 : Int) = (1090832549445348246945792 : Int) * 1 * 1093716518881893238468081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2)) = N3.frac (1090832549445348246945792) (1093716518881893238468081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1790115342514455957355011322697462653106701839780186592591937887535487254074578638220880149373246153485361605856135700448912628921530004240776673616225406329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1093716518881893238468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1785395071908156871248189786314276908151169127238900371750813906125068259540736567303569231503846737023091287809530089005336100449237191923986002859501027328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1090832549445348246945792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 1093716518881893238468081 * (1785395071908156871248189786314276908151169127238900371750813906125068259540736567303569231503846737023091287809530089005336100449237191923986002859501027328 : Int) = (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 1790115342514455957355011322697462653106701839780186592591937887535487254074578638220880149373246153485361605856135700448912628921530004240776673616225406329 * (1090832549445348246945792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))) = N3.frac (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687) (1785395071908156871248189786314276908151169127238900371750813906125068259540736567303569231503846737023091287809530089005336100449237191923986002859501027328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1785395071908156871248189786314276908151169127238900371750813906125068259540736567303569231503846737023091287809530089005336100449237191923986002859501027328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * (892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 : Int) = (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 1 * 1785395071908156871248189786314276908151169127238900371750813906125068259540736567303569231503846737023091287809530089005336100449237191923986002859501027328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2)))) = N3.frac (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687) (892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G017082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((992106424243 : Int) * 549755813888 - (496053212121 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992106424242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (496053212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (992106424242 : Int) = (1 : Int) * 1099511627776 * (496053212121 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) / q11EdgeS002G017082P02LogDown) = N3.frac (1) (992106424242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-582954392917159560081377785732745547198809274505352530155807094342849886247941523191058668009854374022362977692531118954261817369671272 : Int) * 892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 - (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185) * (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) = (-35328090368677257768100624300761537396769966409122347896760197344401156571134385294727768319034739106618705988120734791994187276938265862013679327251091635463 : Int) * 5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 * 892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) = N3.frac (-35328090368677257768100624300761537396769966409122347896760197344401156571134385294727768319034739106618705988120734791994187276938265862013679327251091635463) (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35328090368677257768100624300761537396769966409122347896760197344401156571134385294727768319034739106618705988120734791994187276938265862013679327251091635463 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640) * (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Int) = (42068997415413403137930304339415171776731559522845172525401402708642402965109272753520325559223551529703643158149235553935957100092026783407129731858980714051808982628005801 : Int) * 343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogK : Rat) * L2.lo)) = N3.frac (42068997415413403137930304339415171776731559522845172525401402708642402965109272753520325559223551529703643158149235553935957100092026783407129731858980714051808982628005801) (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-582954392917159560081377785732745547198809274505352530155807094342849886247941523191058668009854374022362977692531118954261817369671272 : Int) * 892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 + (30898631720837027651707742272980900872620848144885340435867121358543307609066518281414476248471275016233640858846419271275623271650077143687 : Int) * 5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185) * (114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880 : Int) = (-11776030122892411325384733085416748527269472071276225326235708594229673651150313072126969779271887472490664888412990764030241988398475659927920052230563665491 : Int) * 5671259009741996890955305533620145193762067510805325738173603916350960601107193388611715715055574790730344678331195913424126407253535185 * 892697535954078435624094893157138454075584563619450185875406953062534129770368283651784615751923368511545643904765044502668050224618595961993001429750513664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) = N3.frac (-11776030122892411325384733085416748527269472071276225326235708594229673651150313072126969779271887472490664888412990764030241988398475659927920052230563665491) (114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992106424242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11776030122892411325384733085416748527269472071276225326235708594229673651150313072126969779271887472490664888412990764030241988398475659927920052230563665491 : Int) * 992106424242 + (1 : Int) * 114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880) * (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) = (-35328090368330810908079714320507856739645410317380965213704416439854067174376309592346208580561479479322832730324570523582421946639331402233197869758922146553 : Int) * 114562850447440065905092177955166101606366685664496107187343892309691879987197263068645692354830165625648357634444847377842399778826053148455768516817982586880 * 992106424242 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) / q11EdgeS002G017082P02LogDown)) = N3.frac (-35328090368330810908079714320507856739645410317380965213704416439854067174376309592346208580561479479322832730324570523582421946639331402233197869758922146553) (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35328090368330810908079714320507856739645410317380965213704416439854067174376309592346208580561479479322832730324570523582421946639331402233197869758922146553 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640) * (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Int) = (42068997415446442885236011039066729799474318193601739459290217731924841819315561954898166652133978928929616994277961107655063342854173117487590838747286931989348523023829079 : Int) * 343688551342320197715276533865498304819100056993488321562031676929075639961591789205937077064490496876945072903334542133527199336478159445367305550453947760640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) / q11EdgeS002G017082P02LogDown)) + ((q11EdgeS002G017082P02LogK : Rat) * L2.hi)) = N3.frac (42068997415446442885236011039066729799474318193601739459290217731924841819315561954898166652133978928929616994277961107655063342854173117487590838747286931989348523023829079) (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411226868280 : Int) * 32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 ≤ (42068997415413403137930304339415171776731559522845172525401402708642402965109272753520325559223551529703643158149235553935957100092026783407129731858980714051808982628005801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27394397129396448307160250883804201779622162107375296705420626432698779677602571007601806498064538248679381919422360566675023575006097195337097462509370886737164542280728576 rfl
  have hInt115 : (42068997415413403137930304339415171776731559522845172525401402708642402965109272753520325559223551529703643158149235553935957100092026783407129731858980714051808982628005801 : Int) * 1099511627776 < ((1411226868280 : Int)+1) * 32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5382297296407708732031618266881900593415181584783242261905697737325676342904458450056682449278381756827617373269303378859415448629591533507288213917893113262835457719271423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogK : Rat) * L2.lo))) = N3.frac (1411226868280) 1099511627776 := root129_rdn_cert (1411226868280 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411226868282 : Int)-1) * 32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 < (42068997415446442885236011039066729799474318193601739459290217731924841819315561954898166652133978928929616994277961107655063342854173117487590838747286931989348523023829079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30945289044997574895881675333520713606875777336805141787131985446219707960656663632550200637542313263854494468792132272431518731689304257913007690128416443711724287692898303 rfl
  have hInt119 : (42068997415446442885236011039066729799474318193601739459290217731924841819315561954898166652133978928929616994277961107655063342854173117487590838747286931989348523023829079 : Int) * 1099511627776 ≤ (1411226868282 : Int) * 32776694425804157039191869150686102373037343692158538967326324170024456020507029457658488947342920005506999292691663945534439023635688728844385676427264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1831405380806582143310193817165388766161566355353397180194338723804748059850365825108288309800606741652504823899531673102920291946384470931377986298847556288275712307101696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) / q11EdgeS002G017082P02LogDown)) + ((q11EdgeS002G017082P02LogK : Rat) * L2.hi))) = N3.frac (1411226868282) 1099511627776 := root129_rup_cert (1411226868282 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P02LogPositive.lo = N3.frac (176403358535) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G017082P02LogPositive.hi = N3.frac (705613434141) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411226868280 : Int) * 137438953472 = (176403358535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogK : Rat) * L2.lo))) = q11EdgeS002G017082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411226868282 : Int) * 549755813888 = (705613434141 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P02LogY * q11EdgeS002G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P02LogY) * q11EdgeS002G017082P02LogP6) / ((1 : Rat) - (q11EdgeS002G017082P02LogY ^ 2))))) + ((q11EdgeS002G017082P02LogUp - q11EdgeS002G017082P02LogDown) / q11EdgeS002G017082P02LogDown)) + ((q11EdgeS002G017082P02LogK : Rat) * L2.hi))) = q11EdgeS002G017082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P02LogValue : QI := ⟨((176403358535 : Rat) / 137438953472), ((705613434141 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082P02LogValue_exact : logI q11EdgeS002G017082P02LogArgument = q11EdgeS002G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P02LogArgument q11EdgeS002G017082P02LogK q11EdgeS002G017082P02LogPositive q11EdgeS002G017082P02LogValue q11EdgeS002G017082P02LogK_exact q11EdgeS002G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02LogArgument = N3.frac (356435045856359710910270852043779607430121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (356435045856359710910270852043779607430121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356435045856359710910270852043779607430120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P02LogPositive.lo = N3.frac (176403358535) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G017082P02LogPositive.hi = N3.frac (705613434141) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G017082P02LogValue.lo = N3.frac (176403358535) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G017082P02LogValue.hi = N3.frac (705613434141) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176403358535 : Int) * 137438953472 = (176403358535 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G017082P02LogPositive.lo = q11EdgeS002G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (705613434141 : Int) * 549755813888 = (705613434141 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G017082P02LogPositive.hi = q11EdgeS002G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P02AtanMagnitude : Rat := ((594609468413164434989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082P02AtanReduced : Rat := ((53615538137500000000 : Rat) / 594609468413164434989)
def q11EdgeS002G017082P02AtanRatio : Rat := ((53615538137500000000 : Rat) / 594609468413164434989)
def q11EdgeS002G017082P02AtanDown : Rat := ((99142228207 : Rat) / 1099511627776)
def q11EdgeS002G017082P02AtanUp : Rat := ((6196389263 : Rat) / 68719476736)
def q11EdgeS002G017082P02AtanIndex : Nat := 0
theorem q11EdgeS002G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P02AtanArgument = q11EdgeS002G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P02AtanArgument = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (594609468413164434989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594609468413164434989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P02AtanMagnitude = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594609468413164434989 : Int) * 53615538137500000000 = (594609468413164434989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082P02AtanArgument = q11EdgeS002G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P02AtanMagnitude = q11EdgeS002G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P02AtanMagnitude = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (594609468413164434989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540993930275664434988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (594609468413164434989 : Int) = (53615538137500000000 : Int) * 1 * (594609468413164434989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P02AtanMagnitude) = N3.frac (53615538137500000000) (594609468413164434989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P02AtanReduced = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hInt14 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 594609468413164434989 = (53615538137500000000 : Int) * 594609468413164434989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P02AtanMagnitude) = q11EdgeS002G017082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P02AtanIndex_exact : atIdx q11EdgeS002G017082P02AtanReduced = q11EdgeS002G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P02AtanReduced = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (594609468413164434989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594609468413164434988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 594609468413164434989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165685163313164434988 rfl
  have hBridge13 : q11EdgeS002G017082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P02AtanIndex]
theorem q11EdgeS002G017082P02AtanRatio_exact : (q11EdgeS002G017082P02AtanReduced - (q11EdgeS002G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P02AtanReduced * ((q11EdgeS002G017082P02AtanIndex : Rat) / 4)) = q11EdgeS002G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P02AtanReduced = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 594609468413164434989) * (594609468413164434989 : Int) = (53615538137500000000 : Int) * 594609468413164434989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P02AtanReduced - ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (594609468413164434989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 594609468413164434989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P02AtanReduced * ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P02AtanReduced * ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (594609468413164434989 : Int) = (53615538137500000000 : Int) * 594609468413164434989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P02AtanReduced - ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P02AtanReduced * ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (594609468413164434989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P02AtanRatio = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hInt35 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (594609468413164434989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 594609468413164434989 = (53615538137500000000 : Int) * 594609468413164434989 := rfl
  have hBridge38 : ((q11EdgeS002G017082P02AtanReduced - ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P02AtanReduced * ((q11EdgeS002G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P02AtanDown_exact : rdn q11EdgeS002G017082P02AtanRatio = q11EdgeS002G017082P02AtanDown := by
  have hBridge1 : q11EdgeS002G017082P02AtanRatio = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hInt2 : 0 < (594609468413164434989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99142228207 : Int) * 594609468413164434989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187925730504346465277 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((99142228207 : Int)+1) * 594609468413164434989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406683737908817969711 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P02AtanRatio) = N3.frac (99142228207) 1099511627776 := root129_rdn_cert (99142228207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99142228207 : Int) * 1099511627776 = (99142228207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P02AtanRatio) = q11EdgeS002G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P02AtanUp_exact : rup q11EdgeS002G017082P02AtanRatio = q11EdgeS002G017082P02AtanUp := by
  have hBridge1 : q11EdgeS002G017082P02AtanRatio = N3.frac (53615538137500000000) (594609468413164434989) := rfl
  have hInt2 : 0 < (594609468413164434989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99142228208 : Int)-1) * 594609468413164434989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187925730504346465276 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (99142228208 : Int) * 594609468413164434989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406683737908817969712 rfl
  have hBridge5 : (rup q11EdgeS002G017082P02AtanRatio) = N3.frac (99142228208) 1099511627776 := root129_rup_cert (99142228208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P02AtanUp = N3.frac (6196389263) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99142228208 : Int) * 68719476736 = (6196389263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P02AtanRatio) = q11EdgeS002G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P02AtanH0 : Rat := ((811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G017082P02AtanH1 : Rat := ((223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G017082P02AtanH2 : Rat := ((110668984394490873350519172598226659937951136298608187214347251399552282383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G017082P02AtanH3 : Rat := ((13070888805496141254818528405549228048008419769949 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G017082P02AtanH4 : Rat := ((1200883762094207374895845 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P02AtanP1 : Rat := ((9829181413848866434849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082P02AtanP2 : Rat := ((96612807266352000936795306747487251561652801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082P02AtanP3 : Rat := ((949624809522189797188248801461150117726267792270805633906824862049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082P02AtanP4 : Rat := ((9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082P02AtanP5 : Rat := ((91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082P02AtanP6 : Rat := ((901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082P02AtanH6_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 6 0 = q11EdgeS002G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P02AtanH5_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 5 1 = q11EdgeS002G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9829181413848866434849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH6)) = q11EdgeS002G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 5 0 q11EdgeS002G017082P02AtanH6 q11EdgeS002G017082P02AtanH5 q11EdgeS002G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e47e8efb229f762e : q11EdgeS002G017082P02AtanH4 = N3.frac (1200883762094207374895845) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanH4_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 4 2 = q11EdgeS002G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH4 = N3.frac (1200883762094207374895845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e47e8efb229f762e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9829181413848866434849 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-893561946713533312259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH5) = N3.frac (-893561946713533312259) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-893561946713533312259 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200883762094207374895845 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH5)) = N3.frac (1200883762094207374895845) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200883762094207374895845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200883762094207374895845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH5)) = q11EdgeS002G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 4 1 q11EdgeS002G017082P02AtanH5 q11EdgeS002G017082P02AtanH4 q11EdgeS002G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de8ee0bf539e65ec : q11EdgeS002G017082P02AtanH3 = N3.frac (13070888805496141254818528405549228048008419769949) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanH3_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 3 3 = q11EdgeS002G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH3 = N3.frac (13070888805496141254818528405549228048008419769949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de8ee0bf539e65ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH4 = N3.frac (1200883762094207374895845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e47e8efb229f762e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-9829181413848866434849 : Int) * (1200883762094207374895845 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-11803704354569287002090726985331304127853302405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH4) = N3.frac (-11803704354569287002090726985331304127853302405) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-11803704354569287002090726985331304127853302405 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13070888805496141254818528405549228048008419769949 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH4)) = N3.frac (13070888805496141254818528405549228048008419769949) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13070888805496141254818528405549228048008419769949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13070888805496141254818528405549228048008419769949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH4)) = q11EdgeS002G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 3 2 q11EdgeS002G017082P02AtanH4 q11EdgeS002G017082P02AtanH3 q11EdgeS002G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdea9b83854a3405 : q11EdgeS002G017082P02AtanH2 = N3.frac (110668984394490873350519172598226659937951136298608187214347251399552282383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanH2_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 2 4 = q11EdgeS002G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH2 = N3.frac (110668984394490873350519172598226659937951136298608187214347251399552282383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdea9b83854a3405
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH3 = N3.frac (13070888805496141254818528405549228048008419769949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de8ee0bf539e65ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9829181413848866434849 : Int) * (13070888805496141254818528405549228048008419769949 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-128476137309467882645713989715441311836069840911161429462787856376552701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH3) = N3.frac (-128476137309467882645713989715441311836069840911161429462787856376552701) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-128476137309467882645713989715441311836069840911161429462787856376552701 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110668984394490873350519172598226659937951136298608187214347251399552282383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH3)) = N3.frac (110668984394490873350519172598226659937951136298608187214347251399552282383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110668984394490873350519172598226659937951136298608187214347251399552282383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110668984394490873350519172598226659937951136298608187214347251399552282383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH3)) = q11EdgeS002G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 2 3 q11EdgeS002G017082P02AtanH3 q11EdgeS002G017082P02AtanH2 q11EdgeS002G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d20d0fa96c7076ff : q11EdgeS002G017082P02AtanH1 = N3.frac (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanH1_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 1 5 = q11EdgeS002G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH1 = N3.frac (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d20d0fa96c7076ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH2 = N3.frac (110668984394490873350519172598226659937951136298608187214347251399552282383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdea9b83854a3405
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9829181413848866434849 : Int) * (110668984394490873350519172598226659937951136298608187214347251399552282383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1087785524499859938166371169860151996189858999289662888160254256145483226398931218760238119965167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH2) = N3.frac (-1087785524499859938166371169860151996189858999289662888160254256145483226398931218760238119965167) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1087785524499859938166371169860151996189858999289662888160254256145483226398931218760238119965167 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH2)) = N3.frac (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH2)) = q11EdgeS002G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 1 4 q11EdgeS002G017082P02AtanH2 q11EdgeS002G017082P02AtanH1 q11EdgeS002G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4cfade894750a950 : q11EdgeS002G017082P02AtanH0 = N3.frac (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanH0_exact : hsum (-q11EdgeS002G017082P02AtanDown ^ 2) 0 6 = q11EdgeS002G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge8 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (-9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P02AtanH0 = N3.frac (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cfade894750a950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P02AtanH1 = N3.frac (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d20d0fa96c7076ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9829181413848866434849 : Int) * (223190853247195698713310907977942820037094115848158877956279114565187587980568326533650781008375313 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2193783386478405880053276960060724747681548887200457257532696516075514163911413616957045534553926252570621258156054482737 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH1) = N3.frac (-2193783386478405880053276960060724747681548887200457257532696516075514163911413616957045534553926252570621258156054482737) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2193783386478405880053276960060724747681548887200457257532696516075514163911413616957045534553926252570621258156054482737 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH1)) = N3.frac (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P02AtanDown ^ 2)) * q11EdgeS002G017082P02AtanH1)) = q11EdgeS002G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P02AtanDown ^ 2) 0 5 q11EdgeS002G017082P02AtanH1 q11EdgeS002G017082P02AtanH0 q11EdgeS002G017082P02AtanH1_exact hBridge33
theorem q11EdgeS002G017082P02AtanP0_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5690dbfbcc08b215 : q11EdgeS002G017082P02AtanP1 = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP1_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP1 = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5690dbfbcc08b215
  have hBridge2 : q11EdgeS002G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP0 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9829181413848866434849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9829181413848866434849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP0 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 0 q11EdgeS002G017082P02AtanP0 q11EdgeS002G017082P02AtanP1 q11EdgeS002G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a63b400abe0db728 : q11EdgeS002G017082P02AtanP2 = N3.frac (96612807266352000936795306747487251561652801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP2_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP2 = N3.frac (96612807266352000936795306747487251561652801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a63b400abe0db728
  have hBridge2 : q11EdgeS002G017082P02AtanP1 = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5690dbfbcc08b215
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9829181413848866434849 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (96612807266352000936795306747487251561652801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP1 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (96612807266352000936795306747487251561652801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96612807266352000936795306747487251561652801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (96612807266352000936795306747487251561652801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP1 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 1 q11EdgeS002G017082P02AtanP1 q11EdgeS002G017082P02AtanP2 q11EdgeS002G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db2ad6269e1e7efb : q11EdgeS002G017082P02AtanP3 = N3.frac (949624809522189797188248801461150117726267792270805633906824862049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP3_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP3 = N3.frac (949624809522189797188248801461150117726267792270805633906824862049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db2ad6269e1e7efb
  have hBridge2 : q11EdgeS002G017082P02AtanP2 = N3.frac (96612807266352000936795306747487251561652801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a63b400abe0db728
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96612807266352000936795306747487251561652801 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (949624809522189797188248801461150117726267792270805633906824862049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP2 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (949624809522189797188248801461150117726267792270805633906824862049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (949624809522189797188248801461150117726267792270805633906824862049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (949624809522189797188248801461150117726267792270805633906824862049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP2 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 2 q11EdgeS002G017082P02AtanP2 q11EdgeS002G017082P02AtanP3 q11EdgeS002G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4358fd4ae3efa41 : q11EdgeS002G017082P02AtanP4 = N3.frac (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP4_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP4 = N3.frac (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4358fd4ae3efa41
  have hBridge2 : q11EdgeS002G017082P02AtanP3 = N3.frac (949624809522189797188248801461150117726267792270805633906824862049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db2ad6269e1e7efb
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (949624809522189797188248801461150117726267792270805633906824862049 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP3 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP3 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 3 q11EdgeS002G017082P02AtanP3 q11EdgeS002G017082P02AtanP4 q11EdgeS002G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e39a4843cf2581c : q11EdgeS002G017082P02AtanP5 = N3.frac (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP5_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP5 = N3.frac (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e39a4843cf2581c
  have hBridge2 : q11EdgeS002G017082P02AtanP4 = N3.frac (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4358fd4ae3efa41
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9334034527885277992084236741636175103371716928062241378236218404297829787333970871145601 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP4 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP4 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 4 q11EdgeS002G017082P02AtanP4 q11EdgeS002G017082P02AtanP5 q11EdgeS002G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0e52be2b9d02f09 : q11EdgeS002G017082P02AtanP6 = N3.frac (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanP6_exact : (q11EdgeS002G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P02AtanP6 = N3.frac (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0e52be2b9d02f09
  have hBridge2 : q11EdgeS002G017082P02AtanP5 = N3.frac (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e39a4843cf2581c
  have hBridge3 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99142228207 : Int) * (99142228207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9829181413848866434849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P02AtanDown ^ 2) = (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanDown) := pow_two q11EdgeS002G017082P02AtanDown
  have hBridge10 : (q11EdgeS002G017082P02AtanDown ^ 2) = N3.frac (9829181413848866434849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91745918697713553248575785715595802820238629938254684450023157703648214718524827780909783075809994085259449249 : Int) * (9829181413848866434849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P02AtanP5 * (q11EdgeS002G017082P02AtanDown ^ 2)) = N3.frac (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P02AtanP5 * (q11EdgeS002G017082P02AtanDown ^ 2)) = q11EdgeS002G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P02AtanDown ^ 2) 5 q11EdgeS002G017082P02AtanP5 q11EdgeS002G017082P02AtanP6 q11EdgeS002G017082P02AtanP5_exact hBridge19
def q11EdgeS002G017082P02AtanSeries : QI := ⟨((1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Rat) / (4095 * 2 ^ 520)), ((1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G017082P02AtanShifted : QI := ⟨((1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Rat) / (4095 * 2 ^ 520)), ((1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G017082P02AtanPositive : QI := ⟨((397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Rat) / (78105926513671875 * 2 ^ 520)), ((397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G017082P02AtanValue : QI := ⟨((1628233987009 : Rat) / 1099511627776), ((1628233987011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9687629407431778 : q11EdgeS002G017082P02AtanSeries.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f6f21e27d9d5a38 : q11EdgeS002G017082P02AtanSeries.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanSeries_exact : atser q11EdgeS002G017082P02AtanRatio = q11EdgeS002G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P02AtanRatio q11EdgeS002G017082P02AtanDown q11EdgeS002G017082P02AtanUp q11EdgeS002G017082P02AtanH0 q11EdgeS002G017082P02AtanP6 q11EdgeS002G017082P02AtanSeries
    q11EdgeS002G017082P02AtanDown_exact q11EdgeS002G017082P02AtanUp_exact q11EdgeS002G017082P02AtanH0_exact q11EdgeS002G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02AtanDown = N3.frac (99142228207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P02AtanUp = N3.frac (6196389263) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G017082P02AtanH0 = N3.frac (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cfade894750a950
  have hBridge7 : q11EdgeS002G017082P02AtanP6 = N3.frac (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0e52be2b9d02f09
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99142228207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99142228207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (99142228207 : Int) * (811214928210897799861561262220888015666175775854004949284125000794228486771393562691381240748689490649738877913259405930703 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (80425655537609951898229119666414247291367389900693038996834182111055456883989781231759680082345381018179004539036475973971006053939521 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) = N3.frac (80425655537609951898229119666414247291367389900693038996834182111055456883989781231759680082345381018179004539036475973971006053939521) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99142228207 : Int) * (901787278860055254105961194551551618808689311011602227475462240110731430597342413712122294633486163403740903012965574464187880478401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) = N3.frac (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat)) = N3.frac (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((80425655537609951898229119666414247291367389900693038996834182111055456883989781231759680082345381018179004539036475973971006053939521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) - ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat))) = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((80425655537609951898229119666414247291367389900693038996834182111055456883989781231759680082345381018179004539036475973971006053939521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (89405200194913144819202578509316255617871349146873866061081802901869564441969303907967434536845576636150572484011686863363366595313272276457007 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1263972470005064521600282737617515144487023014806129328199546704190161777093224606885193289026718705515636622395849087158749455979974752586180964002088923319253 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) + ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat))) = N3.frac (1263972470005064521600282737617515144487023014806129328199546704190161777093224606885193289026718705515636622395849087158749455979974752586180964002088923319253) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6196389263 : Int) * 1099511627776 - (99142228207 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082P02AtanUp - q11EdgeS002G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1263972470005064521600282737617515144487023014806129328199546704190161777093224606885193289026718705515636622395849087158749455979974752586180964002088923319253 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) + ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P02AtanUp - q11EdgeS002G017082P02AtanDown)) = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P02AtanSeries.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9687629407431778
  have hBridge52 : q11EdgeS002G017082P02AtanSeries.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f6f21e27d9d5a38
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) - ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat))) = q11EdgeS002G017082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanH0) + ((q11EdgeS002G017082P02AtanDown * q11EdgeS002G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P02AtanUp - q11EdgeS002G017082P02AtanDown)) = q11EdgeS002G017082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a928abfa6ad660f1 : q11EdgeS002G017082P02AtanShifted.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1816706b92ddbce4 : q11EdgeS002G017082P02AtanShifted.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanShifted_exact : atanS q11EdgeS002G017082P02AtanReduced = q11EdgeS002G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P02AtanReduced q11EdgeS002G017082P02AtanRatio q11EdgeS002G017082P02AtanIndex q11EdgeS002G017082P02AtanSeries q11EdgeS002G017082P02AtanShifted
    q11EdgeS002G017082P02AtanIndex_exact q11EdgeS002G017082P02AtanRatio_exact q11EdgeS002G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02AtanSeries.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9687629407431778
  have hBridge5 : q11EdgeS002G017082P02AtanSeries.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f6f21e27d9d5a38
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P02AtanSeries.lo) = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P02AtanSeries.hi) = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P02AtanShifted.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a928abfa6ad660f1
  have hBridge17 : q11EdgeS002G017082P02AtanShifted.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1816706b92ddbce4
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P02AtanSeries.lo) = q11EdgeS002G017082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P02AtanSeries.hi) = q11EdgeS002G017082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39a54494bc111032 : q11EdgeS002G017082P02AtanPositive.lo = N3.frac (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47a5991ca9771355 : q11EdgeS002G017082P02AtanPositive.hi = N3.frac (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P02AtanPositive_exact : atanP q11EdgeS002G017082P02AtanMagnitude = q11EdgeS002G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P02AtanMagnitude q11EdgeS002G017082P02AtanReduced q11EdgeS002G017082P02AtanShifted q11EdgeS002G017082P02AtanPositive
    q11EdgeS002G017082P02AtanReduced_exact q11EdgeS002G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02AtanMagnitude = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (594609468413164434989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540993930275664434988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P02AtanShifted.lo = N3.frac (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a928abfa6ad660f1
  have hBridge24 : q11EdgeS002G017082P02AtanShifted.hi = N3.frac (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1816706b92ddbce4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1263972470017848081913826725805022785143026030828169837593759761052930024842890504155660229241111359007681622017748578441691616100731612046587649530418181589973 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P02AtanShifted.hi) = N3.frac (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1263972470005008196324159942336279046862562145565090069249584173654543295557396429059594848365256686031878409682568312298084528617250833665225916640554755404843 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P02AtanShifted.lo) = N3.frac (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P02AtanPositive.lo = N3.frac (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a54494bc111032
  have hBridge46 : q11EdgeS002G017082P02AtanPositive.hi = N3.frac (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a5991ca9771355
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P02AtanShifted.hi) = q11EdgeS002G017082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P02AtanShifted.lo) = q11EdgeS002G017082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P02AtanValue_exact : atanI q11EdgeS002G017082P02AtanArgument = q11EdgeS002G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P02AtanArgument q11EdgeS002G017082P02AtanMagnitude q11EdgeS002G017082P02AtanPositive q11EdgeS002G017082P02AtanValue
    q11EdgeS002G017082P02AtanMagnitude_exact q11EdgeS002G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02AtanArgument = N3.frac (594609468413164434989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (594609468413164434989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594609468413164434989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P02AtanPositive.lo = N3.frac (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a54494bc111032
  have hBridge10 : q11EdgeS002G017082P02AtanPositive.hi = N3.frac (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a5991ca9771355
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1628233987009 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31192401407675744552793878782686997951023430981796354982889129465434343636523061170992491547391114558538965200244075045284976437651740680518351875555257803646613522703450112 rfl
  have hInt13 : (397007510709633586861664618640328545808200980245252037065863236580152393301863205051673461533462083722271379215552613865911999305709479391312214770278725085193088586860218687 : Int) * 1099511627776 < ((1628233987009 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236898289379018274601286357387493372615519552589130651275792433581639014289019784873947329014100435912118654229803094770369916873456273010549254534014636596353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P02AtanPositive.lo) = N3.frac (1628233987009) 1099511627776 := root129_rdn_cert (1628233987009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1628233987011 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32373629536234627341493459844753021574790727801827339316930716367493217057255262899635888707933876406995645608489902854738341809201963483659317554082050576898041201645584383 rfl
  have hInt17 : (397007510709878488245254270692527544359333012538451109549039876733724548651864919658139323411206532895424453797775588779512676003847736678633625316429133359388973799083849409 : Int) * 1099511627776 ≤ (1628233987011 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 235717061250459391812586776325427348991752255769099666941750846679580140868287583145303931853557674063661973821557266960916551501906050207408288855487843823101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G017082P02AtanPositive.hi) = N3.frac (1628233987011) 1099511627776 := root129_rup_cert (1628233987011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P02AtanValue.lo = N3.frac (1628233987009) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P02AtanValue.hi = N3.frac (1628233987011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628233987009 : Int) * 1099511627776 = (1628233987009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P02AtanPositive.lo) = q11EdgeS002G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628233987011 : Int) * 1099511627776 = (1628233987011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P02AtanPositive.hi) = q11EdgeS002G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P02 : EV := ⟨⟨((-467510026959 : Rat) / 1099511627776), ((-116877506739 : Rat) / 274877906944)⟩, ⟨((176403358535 : Rat) / 274877906944), ((705613434141 : Rat) / 1099511627776)⟩, ⟨((1628233987009 : Rat) / 1099511627776), ((1628233987011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P02AtU_exact : edge q11EdgeS002G017082P02U q11EdgeS002G017082Y = q11EdgeS002G017082P02 := by
  refine q11Edge082_exact q11EdgeS002G017082P02U q11EdgeS002G017082Y q11EdgeS002G017082P02LogArgument q11EdgeS002G017082P02AtanArgument q11EdgeS002G017082P02LogValue q11EdgeS002G017082P02AtanValue q11EdgeS002G017082P02
    q11EdgeS002G017082P02LogArgument_exact q11EdgeS002G017082P02AtanArgument_exact q11EdgeS002G017082P02LogValue_exact q11EdgeS002G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P02U = N3.frac (594609468413164434989) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (594609468413164434989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594609468413164434989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P02LogValue.lo = N3.frac (176403358535) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G017082P02LogValue.hi = N3.frac (705613434141) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176403358535 : Int) * (274877906944 : Int) = (176403358535 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) = N3.frac (176403358535) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (705613434141 : Int) * (1099511627776 : Int) = (705613434141 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) = N3.frac (705613434141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P02AtanValue.lo = N3.frac (1628233987009) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P02AtanValue.hi = N3.frac (1628233987011) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176403358535 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98474548409 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98474548409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (594609468413164434989 : Int) * (-98474548409 : Int) * (86381515922142231766415441920000 : Int) = (-58553898881701917566201413882501 : Int) * 314254124249208805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-58553898881701917566201413882501) (86381515922142231766415441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1628233987009 : Int) * (2159537898053555794160386048 : Int) = (545616508920341994098359375 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.lo) = N3.frac (545616508920341994098359375) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-58553898881701917566201413882501 : Int) * 2159537898053555794160386048 + (545616508920341994098359375 : Int) * 86381515922142231766415441920000) * (86381515922142231766415441920000 : Int) = (-36729238524888237802267038882501 : Int) * 86381515922142231766415441920000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.lo)) = N3.frac (-36729238524888237802267038882501) (86381515922142231766415441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((705613434141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393898193635 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-393898193635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (594609468413164434989 : Int) * (-393898193635 : Int) * (69105212737713785413132353536000 : Int) = (-46843119105242612159278498219003 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-46843119105242612159278498219003) (69105212737713785413132353536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (24264470764646694316408832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1628233987011 : Int) * (24264470764646694316408832 : Int) = (6130522572146204363203125 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.hi) = N3.frac (6130522572146204363203125) (24264470764646694316408832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (24264470764646694316408832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-46843119105242612159278498219003 : Int) * 24264470764646694316408832 + (6130522572146204363203125 : Int) * 69105212737713785413132353536000) * (69105212737713785413132353536000 : Int) = (-29383390819770222132875998219003 : Int) * 69105212737713785413132353536000 * 24264470764646694316408832 := rfl
  have hBridge77 : ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.hi)) = N3.frac (-29383390819770222132875998219003) (69105212737713785413132353536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86381515922142231766415441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-467510026959 : Int) * 86381515922142231766415441920000 ≤ (-36729238524888237802267038882501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47167083702500698082940209332224 rfl
  have hInt80 : (-36729238524888237802267038882501 : Int) * 1099511627776 < ((-467510026959 : Int)+1) * 86381515922142231766415441920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39214432219641533683475232587775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.lo))) = N3.frac (-467510026959) 1099511627776 := root129_rdn_cert (-467510026959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69105212737713785413132353536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-467510026956 : Int)-1) * 69105212737713785413132353536000 < (-29383390819770222132875998219003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53859609432428617287348804124671 rfl
  have hInt84 : (-29383390819770222132875998219003 : Int) * 1099511627776 ≤ (-467510026956 : Int) * 69105212737713785413132353536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15245603305285168125783549411328 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.hi))) = N3.frac (-467510026956) 1099511627776 := root129_rup_cert (-467510026956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P02.g.lo = N3.frac (-467510026959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-467510026959 : Int) * 1099511627776 = (-467510026959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.lo))) = q11EdgeS002G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P02.g.hi = N3.frac (-116877506739) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-467510026956 : Int) * 274877906944 = (-116877506739 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P02AtanValue.hi))) = q11EdgeS002G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P02.l.lo = N3.frac (176403358535) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176403358535 : Int) * 274877906944 = (176403358535 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.lo) = q11EdgeS002G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P02.l.hi = N3.frac (705613434141) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (705613434141 : Int) * 1099511627776 = (705613434141 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P02LogValue.hi) = q11EdgeS002G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P02.a.lo = N3.frac (1628233987009) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628233987009 : Int) * 1099511627776 = (1628233987009 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P02AtanValue.lo = q11EdgeS002G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P02.a.hi = N3.frac (1628233987011) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1628233987011 : Int) * 1099511627776 = (1628233987011 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P02AtanValue.hi = q11EdgeS002G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P02_exact : edge (q11EdgeS002G017082X - pinnedEdge 2) q11EdgeS002G017082Y = q11EdgeS002G017082P02 := by
  rw [q11EdgeS002G017082P02U_exact]
  exact q11EdgeS002G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
