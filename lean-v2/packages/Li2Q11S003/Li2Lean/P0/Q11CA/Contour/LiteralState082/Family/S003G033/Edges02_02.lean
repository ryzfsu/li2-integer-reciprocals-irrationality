/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P02U : Rat := ((2347668527336945731061 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082P02LogArgument : Rat := ((5867749021077712362131989459974231740185721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082P02AtanArgument : Rat := ((2347668527336945731061 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082P02U_exact : q11EdgeS003G033082X - pinnedEdge 2 = q11EdgeS003G033082P02U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (16 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (2347668527336945731061 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 2) = N3.frac (2347668527336945731061) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P02U = N3.frac (2347668527336945731061) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2347668527336945731061 : Int) * 1304339391976398445000 = (2347668527336945731061 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 2) = q11EdgeS003G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P02LogArgument_exact : q11EdgeS003G033082P02U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P02LogArgument := by
  have hBridge1 : q11EdgeS003G033082P02U = N3.frac (2347668527336945731061) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347668527336945731061 : Int) * (2347668527336945731061 : Int) * (1701301249461360788202647913398418025000000 : Int) = (5511547514248423505351364459974231740185721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082P02U * q11EdgeS003G033082P02U) = N3.frac (5511547514248423505351364459974231740185721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02U ^ 2) = (q11EdgeS003G033082P02U * q11EdgeS003G033082P02U) := pow_two q11EdgeS003G033082P02U
  have hBridge8 : (q11EdgeS003G033082P02U ^ 2) = N3.frac (5511547514248423505351364459974231740185721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5511547514248423505351364459974231740185721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P02U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P02LogArgument = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 = (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P02U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P02AtanArgument_exact : q11EdgeS003G033082P02U / q11EdgeS003G033082Y = q11EdgeS003G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P02U = N3.frac (2347668527336945731061) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2347668527336945731061 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (2347668527336945731061 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P02U / q11EdgeS003G033082Y) = N3.frac (2347668527336945731061) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P02AtanArgument = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2347668527336945731061 : Int) * 596826194825000000000 = (2347668527336945731061 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P02U / q11EdgeS003G033082Y) = q11EdgeS003G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P02LogK : Int := 2
def q11EdgeS003G033082P02LogDown : Rat := ((474023800869 : Rat) / 549755813888)
def q11EdgeS003G033082P02LogUp : Rat := ((948047601739 : Rat) / 1099511627776)
def q11EdgeS003G033082P02LogY : Rat := ((-75732013019 : Rat) / 1023779614757)
theorem q11EdgeS003G033082P02LogK_exact : logRed q11EdgeS003G033082P02LogArgument = q11EdgeS003G033082P02LogK := by
  have hBridge1 : q11EdgeS003G033082P02LogArgument = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17166806669930848435442574840491010844681 : Int) * 5867749021077712362131989459974231740185721 + (-59207922796981891366314971146231340269681 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P02LogArgument.num = (5867749021077712362131989459974231740185721 : Int) ∧ q11EdgeS003G033082P02LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (17166806669930848435442574840491010844681) (-59207922796981891366314971146231340269681) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5867749021077712362131989459974231740185721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5867749021077712362131989459974231740185721 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5867749021077712362131989459974231740185721 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5867749021077712362131989459974231740185721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P02LogArgument / pow2z (2 : Int)) = N3.frac (5867749021077712362131989459974231740185721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6805204997845443152810591653593672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805204997845443152810591653593672099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5867749021077712362131989459974231740185721 : Int) * 3 ≤ (4 : Int) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9617572928148635524846398234451993179442837 rfl
  have hBridge42 : (q11EdgeS003G033082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6805204997845443152810591653593672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805204997845443152810591653593672099999999 rfl
  have hInt45 : (2 : Int) * 6805204997845443152810591653593672100000000 ≤ (5867749021077712362131989459974231740185721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3992837067542250780774785072735351020557163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5867749021077712362131989459974231740185721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G033082P02LogDown_exact : rdn (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK) = q11EdgeS003G033082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogArgument = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5867749021077712362131989459974231740185721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK) = N3.frac (5867749021077712362131989459974231740185721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6805204997845443152810591653593672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (948047601738 : Int) * 6805204997845443152810591653593672100000000 ≤ (5867749021077712362131989459974231740185721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3362214868166841543222236128885099462186496 rfl
  have hInt18 : (5867749021077712362131989459974231740185721 : Int) * 1099511627776 < ((948047601738 : Int)+1) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3442990129678601609588355524708572637813503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK)) = N3.frac (948047601738) 1099511627776 := root129_rdn_cert (948047601738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P02LogDown = N3.frac (474023800869) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948047601738 : Int) * 549755813888 = (474023800869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK)) = q11EdgeS003G033082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P02LogUp_exact : rup (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK) = q11EdgeS003G033082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogArgument = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5867749021077712362131989459974231740185721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (5867749021077712362131989459974231740185721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK) = N3.frac (5867749021077712362131989459974231740185721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6805204997845443152810591653593672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((948047601739 : Int)-1) * 6805204997845443152810591653593672100000000 < (5867749021077712362131989459974231740185721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3362214868166841543222236128885099462186495 rfl
  have hInt18 : (5867749021077712362131989459974231740185721 : Int) * 1099511627776 ≤ (948047601739 : Int) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3442990129678601609588355524708572637813504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK)) = N3.frac (948047601739) 1099511627776 := root129_rup_cert (948047601739 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P02LogUp = N3.frac (948047601739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948047601739 : Int) * 1099511627776 = (948047601739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P02LogArgument / pow2z q11EdgeS003G033082P02LogK)) = q11EdgeS003G033082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P02LogY_exact : logCoordinate q11EdgeS003G033082P02LogDown = q11EdgeS003G033082P02LogY := by
  have hBridge1 : q11EdgeS003G033082P02LogDown = N3.frac (474023800869) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((474023800869 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-75732013019 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P02LogDown - (1 : Rat)) = N3.frac (-75732013019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((474023800869 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1023779614757 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P02LogDown + (1 : Rat)) = N3.frac (1023779614757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75732013019 : Int) * 549755813888 * (1023779614757 : Int) = (-75732013019 : Int) * 549755813888 * (1023779614757 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P02LogDown - (1 : Rat)) / (q11EdgeS003G033082P02LogDown + (1 : Rat))) = N3.frac (-75732013019) (1023779614757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P02LogDown = ((q11EdgeS003G033082P02LogDown - (1 : Rat)) / (q11EdgeS003G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P02LogDown = N3.frac (-75732013019) (1023779614757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt23 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75732013019 : Int) * 1023779614757 = (-75732013019 : Int) * 1023779614757 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P02LogDown = q11EdgeS003G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P02LogH0 : Rat := ((4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612 : Rat) / 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785)
def q11EdgeS003G033082P02LogH1 : Rat := ((1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307 : Rat) / 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465)
def q11EdgeS003G033082P02LogH2 : Rat := ((801075577635355587615878032589127972987332174552133813595448143758459521632 : Rat) / 3989717129728462867906089515076966979658386413867272363925217876403671408785)
def q11EdgeS003G033082P02LogH3 : Rat := ((109222919420600846162979801621892320707715693086975 : Rat) / 761305812425097837996511231327130605410813700129893)
def q11EdgeS003G033082P02LogH4 : Rat := ((11580989735675094523308788 : Rat) / 103764345259607141884735851)
def q11EdgeS003G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P02LogP1 : Rat := ((5735337795909985494361 : Rat) / 1048124699591991332169049)
def q11EdgeS003G033082P02LogP2 : Rat := ((32894099633193610423248878947937433562798321 : Rat) / 1098565385894802075031040737845787309395113564401)
def q11EdgeS003G033082P02LogP3 : Rat := ((188658772888684103929236918467711973565196607455782818673725767881 : Rat) / 1151433515073149456827154261205473875803286122328217132445950325080424649)
def q11EdgeS003G033082P02LogP4 : Rat := ((1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041 : Rat) / 1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801)
def q11EdgeS003G033082P02LogP5 : Rat := ((6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801 : Rat) / 1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249)
def q11EdgeS003G033082P02LogP6 : Rat := ((35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161 : Rat) / 1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201)
theorem q11EdgeS003G033082P02LogH6_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 6 0 = q11EdgeS003G033082P02LogH6 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P02LogH5_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 5 1 = q11EdgeS003G033082P02LogH5 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1048124699591991332169049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH6)) = q11EdgeS003G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 5 0 q11EdgeS003G033082P02LogH6 q11EdgeS003G033082P02LogH5 q11EdgeS003G033082P02LogH6_exact hBridge32
theorem q11EdgeS003G033082P02LogH4_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 4 2 = q11EdgeS003G033082P02LogH4 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH4 = N3.frac (11580989735675094523308788) (103764345259607141884735851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11529371695511904653859539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (1 : Int) * (11529371695511904653859539 : Int) = (5735337795909985494361 : Int) * 1048124699591991332169049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH5) = N3.frac (5735337795909985494361) (11529371695511904653859539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11529371695511904653859539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103764345259607141884735851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11529371695511904653859539 + (5735337795909985494361 : Int) * 9) * (103764345259607141884735851 : Int) = (11580989735675094523308788 : Int) * 9 * 11529371695511904653859539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH5)) = N3.frac (11580989735675094523308788) (103764345259607141884735851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103764345259607141884735851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103764345259607141884735851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11580989735675094523308788 : Int) * 103764345259607141884735851 = (11580989735675094523308788 : Int) * 103764345259607141884735851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH5)) = q11EdgeS003G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 4 1 q11EdgeS003G033082P02LogH5 q11EdgeS003G033082P02LogH4 q11EdgeS003G033082P02LogH5_exact hBridge32
theorem q11EdgeS003G033082P02LogH3_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 3 3 = q11EdgeS003G033082P02LogH3 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH3 = N3.frac (109222919420600846162979801621892320707715693086975) (761305812425097837996511231327130605410813700129893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH4 = N3.frac (11580989735675094523308788) (103764345259607141884735851) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103764345259607141884735851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108757973203585405428073033046732943630116242875699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (11580989735675094523308788 : Int) * (108757973203585405428073033046732943630116242875699 : Int) = (66420888145062962129538367879911011085635744468 : Int) * 1048124699591991332169049 * 103764345259607141884735851 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH4) = N3.frac (66420888145062962129538367879911011085635744468) (108757973203585405428073033046732943630116242875699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108757973203585405428073033046732943630116242875699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (761305812425097837996511231327130605410813700129893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108757973203585405428073033046732943630116242875699 + (66420888145062962129538367879911011085635744468 : Int) * 7) * (761305812425097837996511231327130605410813700129893 : Int) = (109222919420600846162979801621892320707715693086975 : Int) * 7 * 108757973203585405428073033046732943630116242875699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH4)) = N3.frac (109222919420600846162979801621892320707715693086975) (761305812425097837996511231327130605410813700129893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (761305812425097837996511231327130605410813700129893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (761305812425097837996511231327130605410813700129893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109222919420600846162979801621892320707715693086975 : Int) * 761305812425097837996511231327130605410813700129893 = (109222919420600846162979801621892320707715693086975 : Int) * 761305812425097837996511231327130605410813700129893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH4)) = q11EdgeS003G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 3 2 q11EdgeS003G033082P02LogH4 q11EdgeS003G033082P02LogH3 q11EdgeS003G033082P02LogH4_exact hBridge32
theorem q11EdgeS003G033082P02LogH2_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 2 4 = q11EdgeS003G033082P02LogH2 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH2 = N3.frac (801075577635355587615878032589127972987332174552133813595448143758459521632) (3989717129728462867906089515076966979658386413867272363925217876403671408785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH3 = N3.frac (109222919420600846162979801621892320707715693086975) (761305812425097837996511231327130605410813700129893) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (761305812425097837996511231327130605410813700129893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (797943425945692573581217903015393395931677282773454472785043575280734281757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (109222919420600846162979801621892320707715693086975 : Int) * (797943425945692573581217903015393395931677282773454472785043575280734281757 : Int) = (626430337932602806932025914746915411130978355735868162080913695545047975 : Int) * 1048124699591991332169049 * 761305812425097837996511231327130605410813700129893 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH3) = N3.frac (626430337932602806932025914746915411130978355735868162080913695545047975) (797943425945692573581217903015393395931677282773454472785043575280734281757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797943425945692573581217903015393395931677282773454472785043575280734281757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3989717129728462867906089515076966979658386413867272363925217876403671408785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 797943425945692573581217903015393395931677282773454472785043575280734281757 + (626430337932602806932025914746915411130978355735868162080913695545047975 : Int) * 5) * (3989717129728462867906089515076966979658386413867272363925217876403671408785 : Int) = (801075577635355587615878032589127972987332174552133813595448143758459521632 : Int) * 5 * 797943425945692573581217903015393395931677282773454472785043575280734281757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH3)) = N3.frac (801075577635355587615878032589127972987332174552133813595448143758459521632) (3989717129728462867906089515076966979658386413867272363925217876403671408785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3989717129728462867906089515076966979658386413867272363925217876403671408785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3989717129728462867906089515076966979658386413867272363925217876403671408785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (801075577635355587615878032589127972987332174552133813595448143758459521632 : Int) * 3989717129728462867906089515076966979658386413867272363925217876403671408785 = (801075577635355587615878032589127972987332174552133813595448143758459521632 : Int) * 3989717129728462867906089515076966979658386413867272363925217876403671408785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH3)) = q11EdgeS003G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 2 3 q11EdgeS003G033082P02LogH3 q11EdgeS003G033082P02LogH2 q11EdgeS003G033082P02LogH3_exact hBridge32
theorem q11EdgeS003G033082P02LogH1_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 1 5 = q11EdgeS003G033082P02LogH1 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH1 = N3.frac (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307) (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH2 = N3.frac (801075577635355587615878032589127972987332174552133813595448143758459521632) (3989717129728462867906089515076966979658386413867272363925217876403671408785) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3989717129728462867906089515076966979658386413867272363925217876403671408785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (801075577635355587615878032589127972987332174552133813595448143758459521632 : Int) * (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) = (4594439037792478785452811912207325790424682964221161581861803210992564347351011265808103093517152 : Int) * 1048124699591991332169049 * 3989717129728462867906089515076966979658386413867272363925217876403671408785 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH2) = N3.frac (4594439037792478785452811912207325790424682964221161581861803210992564347351011265808103093517152) (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 + (4594439037792478785452811912207325790424682964221161581861803210992564347351011265808103093517152 : Int) * 3) * (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) = (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307 : Int) * 3 * 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH2)) = N3.frac (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307) (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307 : Int) * 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 = (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307 : Int) * 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH2)) = q11EdgeS003G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 1 4 q11EdgeS003G033082P02LogH2 q11EdgeS003G033082P02LogH1 q11EdgeS003G033082P02LogH2_exact hBridge32
theorem q11EdgeS003G033082P02LogH0_exact : hsum (q11EdgeS003G033082P02LogY ^ 2) 0 6 = q11EdgeS003G033082P02LogH0 := by
  have hBridge1 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt2 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge6 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge8 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P02LogH0 = N3.frac (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612) (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P02LogH1 = N3.frac (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307) (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465) := rfl
  have hInt19 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5735337795909985494361 : Int) * (1398501461722348163372910830513818952352321240998406342065327752550907331920450692759179069628082307 : Int) * (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) = (8020878291051545261551482277379403762514260792477841576750788434665101426968501278872383390387263537503927583543792370827 : Int) * 1048124699591991332169049 * 4181721068053667053762374055804834879685689674102555541450397848019744302719299044480112899603695465 := rfl
  have hBridge23 : ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH1) = N3.frac (8020878291051545261551482277379403762514260792477841576750788434665101426968501278872383390387263537503927583543792370827) (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 + (8020878291051545261551482277379403762514260792477841576750788434665101426968501278872383390387263537503927583543792370827 : Int) * 1) * (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) = (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612 : Int) * 1 * 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH1)) = N3.frac (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612) (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612 : Int) * 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 = (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612 : Int) * 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P02LogY ^ 2) * q11EdgeS003G033082P02LogH1)) = q11EdgeS003G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 0 5 q11EdgeS003G033082P02LogH1 q11EdgeS003G033082P02LogH0 q11EdgeS003G033082P02LogH1_exact hBridge32
theorem q11EdgeS003G033082P02LogP0_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P02LogP0 := by
  have hBridge1 : q11EdgeS003G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P02LogP1_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P02LogP1 := by
  have hBridge1 : q11EdgeS003G033082P02LogP1 = N3.frac (5735337795909985494361) (1048124699591991332169049) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5735337795909985494361 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP0 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5735337795909985494361 : Int) * 1048124699591991332169049 = (5735337795909985494361 : Int) * 1048124699591991332169049 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP0 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 0 q11EdgeS003G033082P02LogP0 q11EdgeS003G033082P02LogP1 q11EdgeS003G033082P02LogP0_exact hBridge19
theorem q11EdgeS003G033082P02LogP2_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P02LogP2 := by
  have hBridge1 : q11EdgeS003G033082P02LogP2 = N3.frac (32894099633193610423248878947937433562798321) (1098565385894802075031040737845787309395113564401) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP1 = N3.frac (5735337795909985494361) (1048124699591991332169049) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098565385894802075031040737845787309395113564401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5735337795909985494361 : Int) * (5735337795909985494361 : Int) * (1098565385894802075031040737845787309395113564401 : Int) = (32894099633193610423248878947937433562798321 : Int) * 1048124699591991332169049 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP1 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (32894099633193610423248878947937433562798321) (1098565385894802075031040737845787309395113564401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098565385894802075031040737845787309395113564401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098565385894802075031040737845787309395113564401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32894099633193610423248878947937433562798321 : Int) * 1098565385894802075031040737845787309395113564401 = (32894099633193610423248878947937433562798321 : Int) * 1098565385894802075031040737845787309395113564401 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP1 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 1 q11EdgeS003G033082P02LogP1 q11EdgeS003G033082P02LogP2 q11EdgeS003G033082P02LogP1_exact hBridge19
theorem q11EdgeS003G033082P02LogP3_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P02LogP3 := by
  have hBridge1 : q11EdgeS003G033082P02LogP3 = N3.frac (188658772888684103929236918467711973565196607455782818673725767881) (1151433515073149456827154261205473875803286122328217132445950325080424649) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP2 = N3.frac (32894099633193610423248878947937433562798321) (1098565385894802075031040737845787309395113564401) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1098565385894802075031040737845787309395113564401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151433515073149456827154261205473875803286122328217132445950325080424649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32894099633193610423248878947937433562798321 : Int) * (5735337795909985494361 : Int) * (1151433515073149456827154261205473875803286122328217132445950325080424649 : Int) = (188658772888684103929236918467711973565196607455782818673725767881 : Int) * 1098565385894802075031040737845787309395113564401 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP2 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (188658772888684103929236918467711973565196607455782818673725767881) (1151433515073149456827154261205473875803286122328217132445950325080424649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151433515073149456827154261205473875803286122328217132445950325080424649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151433515073149456827154261205473875803286122328217132445950325080424649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188658772888684103929236918467711973565196607455782818673725767881 : Int) * 1151433515073149456827154261205473875803286122328217132445950325080424649 = (188658772888684103929236918467711973565196607455782818673725767881 : Int) * 1151433515073149456827154261205473875803286122328217132445950325080424649 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP2 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 2 q11EdgeS003G033082P02LogP2 q11EdgeS003G033082P02LogP3 q11EdgeS003G033082P02LogP2_exact hBridge19
theorem q11EdgeS003G033082P02LogP4_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P02LogP4 := by
  have hBridge1 : q11EdgeS003G033082P02LogP4 = N3.frac (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041) (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP3 = N3.frac (188658772888684103929236918467711973565196607455782818673725767881) (1151433515073149456827154261205473875803286122328217132445950325080424649) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1151433515073149456827154261205473875803286122328217132445950325080424649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188658772888684103929236918467711973565196607455782818673725767881 : Int) * (5735337795909985494361 : Int) * (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 : Int) = (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041 : Int) * 1151433515073149456827154261205473875803286122328217132445950325080424649 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP3 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041) (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041 : Int) * 1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 = (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041 : Int) * 1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP3 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 3 q11EdgeS003G033082P02LogP3 q11EdgeS003G033082P02LogP4 q11EdgeS003G033082P02LogP3_exact hBridge19
theorem q11EdgeS003G033082P02LogP5_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P02LogP5 := by
  have hBridge1 : q11EdgeS003G033082P02LogP5 = N3.frac (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801) (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP4 = N3.frac (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041) (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1082021790678468015793709332334010928975846130228214389750861756692356727641936120419041 : Int) * (5735337795909985494361 : Int) * (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 : Int) = (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801 : Int) * 1206845907086195397911219063724339070616360656306653835916420735359233564998354702591663174488801 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP4 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801) (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801 : Int) * 1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 = (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801 : Int) * 1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP4 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 4 q11EdgeS003G033082P02LogP4 q11EdgeS003G033082P02LogP5 q11EdgeS003G033082P02LogP4_exact hBridge19
theorem q11EdgeS003G033082P02LogP6_exact : (q11EdgeS003G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P02LogP6 := by
  have hBridge1 : q11EdgeS003G033082P02LogP6 = N3.frac (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161) (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201) := rfl
  have hBridge2 : q11EdgeS003G033082P02LogP5 = N3.frac (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801) (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249) := rfl
  have hBridge3 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hInt4 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge8 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge10 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge9.trans hBridge8
  have hInt11 : (1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6205760472076420437780238235929633787476135129980432165144968524185499594956780595408408559289298450862527801 : Int) * (5735337795909985494361 : Int) * (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 : Int) = (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161 : Int) * 1264925003818542834749602856057881544463170796104211204935089229780810213290164643683349137795568425875290791057089320249 * 1048124699591991332169049 := rfl
  have hBridge15 : (q11EdgeS003G033082P02LogP5 * (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161) (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161 : Int) * 1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 = (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161 : Int) * 1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 := rfl
  have hBridge19 : (q11EdgeS003G033082P02LogP5 * (q11EdgeS003G033082P02LogY ^ 2)) = q11EdgeS003G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02LogY ^ 2) 5 q11EdgeS003G033082P02LogP5 q11EdgeS003G033082P02LogP6 q11EdgeS003G033082P02LogP5_exact hBridge19
def q11EdgeS003G033082P02LogPositive : QI := ⟨((680640407829 : Rat) / 549755813888), ((340320203915 : Rat) / 274877906944)⟩
theorem q11EdgeS003G033082P02LogPositive_exact : logPos q11EdgeS003G033082P02LogArgument q11EdgeS003G033082P02LogK = q11EdgeS003G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P02LogArgument q11EdgeS003G033082P02LogK q11EdgeS003G033082P02LogDown q11EdgeS003G033082P02LogUp q11EdgeS003G033082P02LogY q11EdgeS003G033082P02LogH0 q11EdgeS003G033082P02LogP6 q11EdgeS003G033082P02LogPositive
    q11EdgeS003G033082P02LogDown_exact q11EdgeS003G033082P02LogUp_exact q11EdgeS003G033082P02LogY_exact q11EdgeS003G033082P02LogH0_exact q11EdgeS003G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02LogDown = N3.frac (474023800869) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082P02LogUp = N3.frac (948047601739) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P02LogY = N3.frac (-75732013019) (1023779614757) := rfl
  have hBridge7 : q11EdgeS003G033082P02LogH0 = N3.frac (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612) (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785) := rfl
  have hBridge8 : q11EdgeS003G033082P02LogP6 = N3.frac (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161) (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (474023800869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474023800868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1023779614757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023779614756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75732013019 : Int) * 1 < (0 : Int) * 1023779614757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75732013018 rfl
  have hBridge16 : q11EdgeS003G033082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082P02LogY) = N3.frac (75732013019) (1023779614757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75732013019) (1023779614757))
  have hInt18 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75732013019 : Int) * (4390986016522302467668925378517938955327401069293569666676834969625172490477388991641677145852031859195386518596358287033612 : Int) * (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) = (-332538210169513959585358883347660055889901997187175139129753556385368032598954276640134775792660838608187786691076491399618042874594628 : Int) * 1023779614757 * 4382965138231250922407373896240559551564886808501091825100084181190507389050420490362804762461644595657882591012814494662785 := rfl
  have hBridge22 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0) = N3.frac (-332538210169513959585358883347660055889901997187175139129753556385368032598954276640134775792660838608187786691076491399618042874594628) (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-332538210169513959585358883347660055889901997187175139129753556385368032598954276640134775792660838608187786691076491399618042874594628 : Int) * (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) = (-665076420339027919170717766695320111779803994374350278259507112770736065197908553280269551585321677216375573382152982799236085749189256 : Int) * 1 * 4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) = N3.frac (-665076420339027919170717766695320111779803994374350278259507112770736065197908553280269551585321677216375573382152982799236085749189256) (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1357326132419360340310226493722626914779584558241473836198152689053345000021430893895914211737146677717307910222201804640892445694762108273000649789571727157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75732013019 : Int) * (35592132587864088276179860446876089754419657826010169843934502186902337193625541574152960323435144333787942075938547622843091230161 : Int) * (1357326132419360340310226493722626914779584558241473836198152689053345000021430893895914211737146677717307910222201804640892445694762108273000649789571727157 : Int) = (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 1023779614757 * 1325799139633708697395012799888201549268411185071015263544204675431622787440747422231117422023789965059119556440443343713109757725589974166773201 := rfl
  have hBridge32 : ((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) = N3.frac (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059) (1357326132419360340310226493722626914779584558241473836198152689053345000021430893895914211737146677717307910222201804640892445694762108273000649789571727157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1023779614757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75732013019 : Int) * (-75732013019 : Int) * (1048124699591991332169049 : Int) = (5735337795909985494361 : Int) * 1023779614757 * 1023779614757 := rfl
  have hBridge37 : (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) = N3.frac (5735337795909985494361) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082P02LogY ^ 2) = (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogY) := pow_two q11EdgeS003G033082P02LogY
  have hBridge39 : (q11EdgeS003G033082P02LogY ^ 2) = N3.frac (5735337795909985494361) (1048124699591991332169049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1048124699591991332169049 - (5735337795909985494361 : Int) * 1) * (1048124699591991332169049 : Int) = (1042389361796081346674688 : Int) * 1 * 1048124699591991332169049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2)) = N3.frac (1042389361796081346674688) (1048124699591991332169049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1357326132419360340310226493722626914779584558241473836198152689053345000021430893895914211737146677717307910222201804640892445694762108273000649789571727157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1048124699591991332169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1349898844548297405650835862121314591643693875710446696431168339224222507763155026148915041214347074795283173783211783183405807691895731141191015596434653184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1042389361796081346674688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 1048124699591991332169049 * (1349898844548297405650835862121314591643693875710446696431168339224222507763155026148915041214347074795283173783211783183405807691895731141191015596434653184 : Int) = (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 1357326132419360340310226493722626914779584558241473836198152689053345000021430893895914211737146677717307910222201804640892445694762108273000649789571727157 * (1042389361796081346674688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))) = N3.frac (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059) (1349898844548297405650835862121314591643693875710446696431168339224222507763155026148915041214347074795283173783211783183405807691895731141191015596434653184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1349898844548297405650835862121314591643693875710446696431168339224222507763155026148915041214347074795283173783211783183405807691895731141191015596434653184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * (674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 : Int) = (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 1 * 1349898844548297405650835862121314591643693875710446696431168339224222507763155026148915041214347074795283173783211783183405807691895731141191015596434653184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2)))) = N3.frac (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059) (674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G033082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((948047601739 : Int) * 549755813888 - (474023800869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (948047601738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (474023800869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (948047601738 : Int) = (1 : Int) * 1099511627776 * (474023800869 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) / q11EdgeS003G033082P02LogDown) = N3.frac (1) (948047601738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-665076420339027919170717766695320111779803994374350278259507112770736065197908553280269551585321677216375573382152982799236085749189256 : Int) * 674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 - (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245) * (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) = (-115544764223806721322511429210306098894816101006080427621172256645300646017625715460531532303490612895702905862695447301531369374855931989639365379529902756833 : Int) * 4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 * 674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) = N3.frac (-115544764223806721322511429210306098894816101006080427621172256645300646017625715460531532303490612895702905862695447301531369374855931989639365379529902756833) (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-115544764223806721322511429210306098894816101006080427621172256645300646017625715460531532303490612895702905862695447301531369374855931989639365379529902756833 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) * (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Int) = (92045211174739786495170298174480476321463329640809878776121310442370598902405551510624910588989545309365035955749580683568308846752728873244407305898694435105974068451122159 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogK : Rat) * L2.lo)) = N3.frac (92045211174739786495170298174480476321463329640809878776121310442370598902405551510624910588989545309365035955749580683568308846752728873244407305898694435105974068451122159) (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-665076420339027919170717766695320111779803994374350278259507112770736065197908553280269551585321677216375573382152982799236085749189256 : Int) * 674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 + (2695463848518097294734218458948423187161522039268927419447248917801771771629177438304677745111780801488572510880195975217104486836757577466059 : Int) * 4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245) * (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) = (-115544764223800494801021352405555262850175930148518084505261545422961722872625593367739068903608129090111697649044008699031236122153180478274772469525956160543 : Int) * 4487190360711751321720422146509218148299216493295559021314846205987487440387401409672491290874987399131278073997436213796171659924718245 * 674949422274148702825417931060657295821846937855223348215584169612111253881577513074457520607173537397641586891605891591702903845947865570595507798217326592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) = N3.frac (-115544764223800494801021352405555262850175930148518084505261545422961722872625593367739068903608129090111697649044008699031236122153180478274772469525956160543) (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (948047601738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-115544764223800494801021352405555262850175930148518084505261545422961722872625593367739068903608129090111697649044008699031236122153180478274772469525956160543 : Int) * 948047601738 + (1 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) * (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) = (-115544764222978208471413526689942506046994225081447159156520074307928761534002193348894284322276176101731840833953622005121866243706220636594614658996270165023 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 * 948047601738 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) / q11EdgeS003G033082P02LogDown)) = N3.frac (-115544764222978208471413526689942506046994225081447159156520074307928761534002193348894284322276176101731840833953622005121866243706220636594614658996270165023) (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115544764222978208471413526689942506046994225081447159156520074307928761534002193348894284322276176101731840833953622005121866243706220636594614658996270165023 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760) * (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Int) = (92045211174818799638009447238145568441762534595470617417669529051590860516060786948346279853371038005094583637686263972886208092669984366658483579665953285325517108060447761 : Int) * 779566582726641751763357710375059176674233213222782967188999715901988498233222027600998436301285435694276032859804804788416853942069784734037811506941012213760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) / q11EdgeS003G033082P02LogDown)) + ((q11EdgeS003G033082P02LogK : Rat) * L2.hi)) = N3.frac (92045211174818799638009447238145568441762534595470617417669529051590860516060786948346279853371038005094583637686263972886208092669984366658483579665953285325517108060447761) (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1361280815658 : Int) * 74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 ≤ (92045211174739786495170298174480476321463329640809878776121310442370598902405551510624910588989545309365035955749580683568308846752728873244407305898694435105974068451122159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49302828373643447219687193935275356566913470902445962014862877985458866312883302324935747117966129684916550104589146565057637577401640685438936969570539064738572135913488384 rfl
  have hInt115 : (92045211174739786495170298174480476321463329640809878776121310442370598902405551510624910588989545309365035955749580683568308846752728873244407305898694435105974068451122159 : Int) * 1099511627776 < ((1361280815658 : Int)+1) * 74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25042434413855193962578823060637116794505559594416732457354654735296567554878502980640428218994227570473238795767604379882629407735324564007723215951636935261427864086511615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogK : Rat) * L2.lo))) = N3.frac (1361280815658) 1099511627776 := root129_rdn_cert (1361280815658 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1361280815660 : Int)-1) * 74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 < (92045211174818799638009447238145568441762534595470617417669529051590860516060786948346279853371038005094583637686263972886208092669984366658483579665953285325517108060447761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61833434884915191166532870638532935063167462012768095359510034215339777838664089239030303511255028055936916808733748231361880362453726797251662962480305512479007900524609535 rfl
  have hInt119 : (92045211174818799638009447238145568441762534595470617417669529051590860516060786948346279853371038005094583637686263972886208092669984366658483579665953285325517108060447761 : Int) * 1099511627776 ≤ (1361280815660 : Int) * 74345262787498641182266016995912473361419030496862694472217532720755433867761805305576175336960357255389788900356750944940266985136965249446660185522176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12511827902583450015733146357379538298251568484094599112707498505415656029097716066545871825705329199452872091623002713578386622683238452194997223041870487520992099475390464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) / q11EdgeS003G033082P02LogDown)) + ((q11EdgeS003G033082P02LogK : Rat) * L2.hi))) = N3.frac (1361280815660) 1099511627776 := root129_rup_cert (1361280815660 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082P02LogPositive.lo = N3.frac (680640407829) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G033082P02LogPositive.hi = N3.frac (340320203915) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1361280815658 : Int) * 549755813888 = (680640407829 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogK : Rat) * L2.lo))) = q11EdgeS003G033082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1361280815660 : Int) * 274877906944 = (340320203915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082P02LogY * q11EdgeS003G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P02LogY) * q11EdgeS003G033082P02LogP6) / ((1 : Rat) - (q11EdgeS003G033082P02LogY ^ 2))))) + ((q11EdgeS003G033082P02LogUp - q11EdgeS003G033082P02LogDown) / q11EdgeS003G033082P02LogDown)) + ((q11EdgeS003G033082P02LogK : Rat) * L2.hi))) = q11EdgeS003G033082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082P02LogValue : QI := ⟨((680640407829 : Rat) / 549755813888), ((340320203915 : Rat) / 274877906944)⟩
theorem q11EdgeS003G033082P02LogValue_exact : logI q11EdgeS003G033082P02LogArgument = q11EdgeS003G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P02LogArgument q11EdgeS003G033082P02LogK q11EdgeS003G033082P02LogPositive q11EdgeS003G033082P02LogValue q11EdgeS003G033082P02LogK_exact q11EdgeS003G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02LogArgument = N3.frac (5867749021077712362131989459974231740185721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (5867749021077712362131989459974231740185721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5867749021077712362131989459974231740185720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P02LogPositive.lo = N3.frac (680640407829) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G033082P02LogPositive.hi = N3.frac (340320203915) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G033082P02LogValue.lo = N3.frac (680640407829) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G033082P02LogValue.hi = N3.frac (340320203915) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (680640407829 : Int) * 549755813888 = (680640407829 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G033082P02LogPositive.lo = q11EdgeS003G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (340320203915 : Int) * 274877906944 = (340320203915 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G033082P02LogPositive.hi = q11EdgeS003G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P02AtanMagnitude : Rat := ((2347668527336945731061 : Rat) / 596826194825000000000)
def q11EdgeS003G033082P02AtanReduced : Rat := ((596826194825000000000 : Rat) / 2347668527336945731061)
def q11EdgeS003G033082P02AtanRatio : Rat := ((39636251963054268939 : Rat) / 9987500304172782924244)
def q11EdgeS003G033082P02AtanDown : Rat := ((4363506241 : Rat) / 1099511627776)
def q11EdgeS003G033082P02AtanUp : Rat := ((2181753121 : Rat) / 549755813888)
def q11EdgeS003G033082P02AtanIndex : Nat := 1
theorem q11EdgeS003G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P02AtanArgument = q11EdgeS003G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P02AtanArgument = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (2347668527336945731061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2347668527336945731061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P02AtanMagnitude = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2347668527336945731061 : Int) * 596826194825000000000 = (2347668527336945731061 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082P02AtanArgument = q11EdgeS003G033082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P02AtanMagnitude = q11EdgeS003G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P02AtanMagnitude = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (2347668527336945731061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750842332511945731060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (2347668527336945731061 : Int) = (596826194825000000000 : Int) * 1 * (2347668527336945731061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P02AtanMagnitude) = N3.frac (596826194825000000000) (2347668527336945731061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P02AtanReduced = N3.frac (596826194825000000000) (2347668527336945731061) := rfl
  have hInt14 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 2347668527336945731061 = (596826194825000000000 : Int) * 2347668527336945731061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P02AtanMagnitude) = q11EdgeS003G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P02AtanIndex_exact : atIdx q11EdgeS003G033082P02AtanReduced = q11EdgeS003G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P02AtanReduced = N3.frac (596826194825000000000) (2347668527336945731061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2347668527336945731061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347668527336945731060 rfl
  have hInt12 : (1 : Int) * 2347668527336945731061 ≤ (596826194825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2426941031263054268939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2347668527336945731061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347668527336945731060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (596826194825000000000 : Int) * 8 < (3 : Int) * 2347668527336945731061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2268396023410837193182 rfl
  have hBridge25 : q11EdgeS003G033082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P02AtanIndex]
theorem q11EdgeS003G033082P02AtanRatio_exact : (q11EdgeS003G033082P02AtanReduced - (q11EdgeS003G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P02AtanReduced * ((q11EdgeS003G033082P02AtanIndex : Rat) / 4)) = q11EdgeS003G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P02AtanReduced = N3.frac (596826194825000000000) (2347668527336945731061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9390674109347782924244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 4 - (1 : Int) * 2347668527336945731061) * (9390674109347782924244 : Int) = (39636251963054268939 : Int) * 2347668527336945731061 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P02AtanReduced - ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (39636251963054268939) (9390674109347782924244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (1 : Int) * (2347668527336945731061 : Int) = (149206548706250000000 : Int) * 2347668527336945731061 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P02AtanReduced * ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (149206548706250000000) (2347668527336945731061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2347668527336945731061 + (149206548706250000000 : Int) * 1) * (2347668527336945731061 : Int) = (2496875076043195731061 : Int) * 1 * 2347668527336945731061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P02AtanReduced * ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2496875076043195731061) (2347668527336945731061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9390674109347782924244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2347668527336945731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9987500304172782924244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2496875076043195731061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39636251963054268939 : Int) * 2347668527336945731061 * (9987500304172782924244 : Int) = (39636251963054268939 : Int) * 9390674109347782924244 * (2496875076043195731061 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P02AtanReduced - ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P02AtanReduced * ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39636251963054268939) (9987500304172782924244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P02AtanRatio = N3.frac (39636251963054268939) (9987500304172782924244) := rfl
  have hInt35 : (9987500304172782924244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9987500304172782924244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (39636251963054268939 : Int) * 9987500304172782924244 = (39636251963054268939 : Int) * 9987500304172782924244 := rfl
  have hBridge38 : ((q11EdgeS003G033082P02AtanReduced - ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P02AtanReduced * ((q11EdgeS003G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P02AtanDown_exact : rdn q11EdgeS003G033082P02AtanRatio = q11EdgeS003G033082P02AtanDown := by
  have hBridge1 : q11EdgeS003G033082P02AtanRatio = N3.frac (39636251963054268939) (9987500304172782924244) := rfl
  have hInt2 : 0 < (9987500304172782924244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4363506241 : Int) * 9987500304172782924244 ≤ (39636251963054268939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5590138021468642242860 rfl
  have hInt4 : (39636251963054268939 : Int) * 1099511627776 < ((4363506241 : Int)+1) * 9987500304172782924244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4397362282704140681383 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P02AtanRatio) = N3.frac (4363506241) 1099511627776 := root129_rdn_cert (4363506241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4363506241 : Int) * 1099511627776 = (4363506241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P02AtanRatio) = q11EdgeS003G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P02AtanUp_exact : rup q11EdgeS003G033082P02AtanRatio = q11EdgeS003G033082P02AtanUp := by
  have hBridge1 : q11EdgeS003G033082P02AtanRatio = N3.frac (39636251963054268939) (9987500304172782924244) := rfl
  have hInt2 : 0 < (9987500304172782924244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4363506242 : Int)-1) * 9987500304172782924244 < (39636251963054268939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5590138021468642242859 rfl
  have hInt4 : (39636251963054268939 : Int) * 1099511627776 ≤ (4363506242 : Int) * 9987500304172782924244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4397362282704140681384 rfl
  have hBridge5 : (rup q11EdgeS003G033082P02AtanRatio) = N3.frac (4363506242) 1099511627776 := root129_rup_cert (4363506242 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P02AtanUp = N3.frac (2181753121) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4363506242 : Int) * 549755813888 = (2181753121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P02AtanRatio) = q11EdgeS003G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P02AtanH0 : Rat := ((8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G033082P02AtanH1 : Rat := ((2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G033082P02AtanH2 : Rat := ((1224411241564442826587553258749681612309379734402478021837750662720124711493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G033082P02AtanH3 : Rat := ((144686889719252261131818678769664988424485331048255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082P02AtanH4 : Rat := ((13298012654080483708217207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P02AtanP1 : Rat := ((19040186715245950081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P02AtanP2 : Rat := ((362528710151428362154679239272343906561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P02AtanP3 : Rat := ((6902614330920475904998301754617229410042004901993534381441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P02AtanP4 : Rat := ((131427065684058357601627919019217041944599619024297583664456377598906698846721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P02AtanP5 : Rat := ((2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P02AtanP6 : Rat := ((47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P02AtanH6_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 6 0 = q11EdgeS003G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P02AtanH5_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 5 1 = q11EdgeS003G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19040186715245950081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH6)) = q11EdgeS003G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 5 0 q11EdgeS003G033082P02AtanH6 q11EdgeS003G033082P02AtanH5 q11EdgeS003G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5cd191c1be45ef1 : q11EdgeS003G033082P02AtanH4 = N3.frac (13298012654080483708217207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanH4_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 4 2 = q11EdgeS003G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH4 = N3.frac (13298012654080483708217207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5cd191c1be45ef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19040186715245950081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19040186715245950081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH5) = N3.frac (-19040186715245950081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19040186715245950081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298012654080483708217207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH5)) = N3.frac (13298012654080483708217207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298012654080483708217207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298012654080483708217207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH5)) = q11EdgeS003G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 4 1 q11EdgeS003G033082P02AtanH5 q11EdgeS003G033082P02AtanH4 q11EdgeS003G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ef3852e9f6717f0b : q11EdgeS003G033082P02AtanH3 = N3.frac (144686889719252261131818678769664988424485331048255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanH3_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 3 3 = q11EdgeS003G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH3 = N3.frac (144686889719252261131818678769664988424485331048255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef3852e9f6717f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH4 = N3.frac (13298012654080483708217207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5cd191c1be45ef1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19040186715245950081 : Int) * (13298012654080483708217207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-253196643875395763731381321004360207427243767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH4) = N3.frac (-253196643875395763731381321004360207427243767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-253196643875395763731381321004360207427243767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686889719252261131818678769664988424485331048255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH4)) = N3.frac (144686889719252261131818678769664988424485331048255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686889719252261131818678769664988424485331048255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686889719252261131818678769664988424485331048255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH4)) = q11EdgeS003G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 3 2 q11EdgeS003G033082P02AtanH4 q11EdgeS003G033082P02AtanH3 q11EdgeS003G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba4e957655540777 : q11EdgeS003G033082P02AtanH2 = N3.frac (1224411241564442826587553258749681612309379734402478021837750662720124711493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanH2_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 2 4 = q11EdgeS003G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH2 = N3.frac (1224411241564442826587553258749681612309379734402478021837750662720124711493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba4e957655540777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH3 = N3.frac (144686889719252261131818678769664988424485331048255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef3852e9f6717f0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19040186715245950081 : Int) * (144686889719252261131818678769664988424485331048255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2754865395502762734381853032183831813321226465183228104486955132158655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH3) = N3.frac (-2754865395502762734381853032183831813321226465183228104486955132158655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2754865395502762734381853032183831813321226465183228104486955132158655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224411241564442826587553258749681612309379734402478021837750662720124711493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH3)) = N3.frac (1224411241564442826587553258749681612309379734402478021837750662720124711493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224411241564442826587553258749681612309379734402478021837750662720124711493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224411241564442826587553258749681612309379734402478021837750662720124711493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH3)) = q11EdgeS003G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 2 3 q11EdgeS003G033082P02AtanH3 q11EdgeS003G033082P02AtanH2 q11EdgeS003G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cbe9a5e29717f58 : q11EdgeS003G033082P02AtanH1 = N3.frac (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanH1_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 1 5 = q11EdgeS003G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH1 = N3.frac (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cbe9a5e29717f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH2 = N3.frac (1224411241564442826587553258749681612309379734402478021837750662720124711493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba4e957655540777
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19040186715245950081 : Int) * (1224411241564442826587553258749681612309379734402478021837750662720124711493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23313018655633104167209465621519723022754130640131993037210668009877878839266044768616804980933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH2) = N3.frac (-23313018655633104167209465621519723022754130640131993037210668009877878839266044768616804980933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23313018655633104167209465621519723022754130640131993037210668009877878839266044768616804980933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH2)) = N3.frac (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH2)) = q11EdgeS003G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 1 4 q11EdgeS003G033082P02AtanH2 q11EdgeS003G033082P02AtanH1 q11EdgeS003G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4bc714d5d415466c : q11EdgeS003G033082P02AtanH0 = N3.frac (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanH0_exact : hsum (-q11EdgeS003G033082P02AtanDown ^ 2) 0 6 = q11EdgeS003G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge8 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (-19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P02AtanH0 = N3.frac (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc714d5d415466c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P02AtanH1 = N3.frac (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cbe9a5e29717f58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19040186715245950081 : Int) * (2467041713469995512062082861160211172643100969191293817295795846366653905397800569231752593606764347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-46972934858769014209132416535553148012684808201888372501200826518201244897931411272237408876182704112054593878292562107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH1) = N3.frac (-46972934858769014209132416535553148012684808201888372501200826518201244897931411272237408876182704112054593878292562107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-46972934858769014209132416535553148012684808201888372501200826518201244897931411272237408876182704112054593878292562107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH1)) = N3.frac (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P02AtanDown ^ 2)) * q11EdgeS003G033082P02AtanH1)) = q11EdgeS003G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P02AtanDown ^ 2) 0 5 q11EdgeS003G033082P02AtanH1 q11EdgeS003G033082P02AtanH0 q11EdgeS003G033082P02AtanH1_exact hBridge33
theorem q11EdgeS003G033082P02AtanP0_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1396df876daf57a9 : q11EdgeS003G033082P02AtanP1 = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP1_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP1 = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1396df876daf57a9
  have hBridge2 : q11EdgeS003G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP0 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19040186715245950081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19040186715245950081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP0 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 0 q11EdgeS003G033082P02AtanP0 q11EdgeS003G033082P02AtanP1 q11EdgeS003G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ece2857e2e3fe4e : q11EdgeS003G033082P02AtanP2 = N3.frac (362528710151428362154679239272343906561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP2_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP2 = N3.frac (362528710151428362154679239272343906561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ece2857e2e3fe4e
  have hBridge2 : q11EdgeS003G033082P02AtanP1 = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1396df876daf57a9
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19040186715245950081 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (362528710151428362154679239272343906561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP1 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (362528710151428362154679239272343906561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362528710151428362154679239272343906561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (362528710151428362154679239272343906561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP1 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 1 q11EdgeS003G033082P02AtanP1 q11EdgeS003G033082P02AtanP2 q11EdgeS003G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e04f042fffa9441d : q11EdgeS003G033082P02AtanP3 = N3.frac (6902614330920475904998301754617229410042004901993534381441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP3_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP3 = N3.frac (6902614330920475904998301754617229410042004901993534381441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e04f042fffa9441d
  have hBridge2 : q11EdgeS003G033082P02AtanP2 = N3.frac (362528710151428362154679239272343906561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ece2857e2e3fe4e
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362528710151428362154679239272343906561 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6902614330920475904998301754617229410042004901993534381441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP2 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (6902614330920475904998301754617229410042004901993534381441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6902614330920475904998301754617229410042004901993534381441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6902614330920475904998301754617229410042004901993534381441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP2 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 2 q11EdgeS003G033082P02AtanP2 q11EdgeS003G033082P02AtanP3 q11EdgeS003G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_817d46893abe14be : q11EdgeS003G033082P02AtanP4 = N3.frac (131427065684058357601627919019217041944599619024297583664456377598906698846721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP4_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP4 = N3.frac (131427065684058357601627919019217041944599619024297583664456377598906698846721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_817d46893abe14be
  have hBridge2 : q11EdgeS003G033082P02AtanP3 = N3.frac (6902614330920475904998301754617229410042004901993534381441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e04f042fffa9441d
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6902614330920475904998301754617229410042004901993534381441 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (131427065684058357601627919019217041944599619024297583664456377598906698846721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP3 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (131427065684058357601627919019217041944599619024297583664456377598906698846721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131427065684058357601627919019217041944599619024297583664456377598906698846721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (131427065684058357601627919019217041944599619024297583664456377598906698846721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP3 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 3 q11EdgeS003G033082P02AtanP3 q11EdgeS003G033082P02AtanP4 q11EdgeS003G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a727e25ab020b0e : q11EdgeS003G033082P02AtanP5 = N3.frac (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP5_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP5 = N3.frac (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a727e25ab020b0e
  have hBridge2 : q11EdgeS003G033082P02AtanP4 = N3.frac (131427065684058357601627919019217041944599619024297583664456377598906698846721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_817d46893abe14be
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131427065684058357601627919019217041944599619024297583664456377598906698846721 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP4 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP4 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 4 q11EdgeS003G033082P02AtanP4 q11EdgeS003G033082P02AtanP5 q11EdgeS003G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e61e6dec66991a8b : q11EdgeS003G033082P02AtanP6 = N3.frac (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanP6_exact : (q11EdgeS003G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P02AtanP6 = N3.frac (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e61e6dec66991a8b
  have hBridge2 : q11EdgeS003G033082P02AtanP5 = N3.frac (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a727e25ab020b0e
  have hBridge3 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4363506241 : Int) * (4363506241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19040186715245950081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P02AtanDown ^ 2) = (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanDown) := pow_two q11EdgeS003G033082P02AtanDown
  have hBridge10 : (q11EdgeS003G033082P02AtanDown ^ 2) = N3.frac (19040186715245950081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2502395870061364825141821639543639504149801304163346788506178470126104248797260693604308636534401 : Int) * (19040186715245950081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P02AtanP5 * (q11EdgeS003G033082P02AtanDown ^ 2)) = N3.frac (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P02AtanP5 * (q11EdgeS003G033082P02AtanDown ^ 2)) = q11EdgeS003G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P02AtanDown ^ 2) 5 q11EdgeS003G033082P02AtanP5 q11EdgeS003G033082P02AtanP6 q11EdgeS003G033082P02AtanP5_exact hBridge19
def q11EdgeS003G033082P02AtanSeries : QI := ⟨((613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799 : Rat) / (45045 * 2 ^ 520)), ((613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G033082P02AtanShifted : QI := ⟨((3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082P02AtanPositive : QI := ⟨((19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G033082P02AtanValue : QI := ⟨((1453388454179 : Rat) / 1099511627776), ((1453388454181 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_99ec34968ad22449 : q11EdgeS003G033082P02AtanSeries.lo = N3.frac (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75670812a3896698 : q11EdgeS003G033082P02AtanSeries.hi = N3.frac (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanSeries_exact : atser q11EdgeS003G033082P02AtanRatio = q11EdgeS003G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P02AtanRatio q11EdgeS003G033082P02AtanDown q11EdgeS003G033082P02AtanUp q11EdgeS003G033082P02AtanH0 q11EdgeS003G033082P02AtanP6 q11EdgeS003G033082P02AtanSeries
    q11EdgeS003G033082P02AtanDown_exact q11EdgeS003G033082P02AtanUp_exact q11EdgeS003G033082P02AtanH0_exact q11EdgeS003G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02AtanDown = N3.frac (4363506241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P02AtanUp = N3.frac (2181753121) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P02AtanH0 = N3.frac (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc714d5d415466c
  have hBridge7 : q11EdgeS003G033082P02AtanP6 = N3.frac (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e61e6dec66991a8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4363506241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4363506241 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4363506241 : Int) * (8947448854636279494143550798573900591404417887345057583585733469586825809043456807980448911706801403221292436291691771985733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (39042248918233707357715706859477749130306768406402193686480727153104698109140998021836627432214285885103667049844891943508094908459653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) = N3.frac (39042248918233707357715706859477749130306768406402193686480727153104698109140998021836627432214285885103667049844891943508094908459653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4363506241 : Int) * (47646084601428729245369268525852505418395545100501073179346134782178258956382629206962573188272161451787350485236481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) = N3.frac (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat)) = N3.frac (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((39042248918233707357715706859477749130306768406402193686480727153104698109140998021836627432214285885103667049844891943508094908459653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) - ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat))) = N3.frac (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((39042248918233707357715706859477749130306768406402193686480727153104698109140998021836627432214285885103667049844891943508094908459653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (207903987517548257578868023562162277238655277252633405045274571421262008530689749328570068760444844501433724447183763204377921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (613589376049962701117558220932145853943792195377897979924409600552405020477206035670173035347944304081286444222927400214701220497944295101446132094812506416329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) + ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat))) = N3.frac (613589376049962701117558220932145853943792195377897979924409600552405020477206035670173035347944304081286444222927400214701220497944295101446132094812506416329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2181753121 : Int) * 1099511627776 - (4363506241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082P02AtanUp - q11EdgeS003G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((613589376049962701117558220932145853943792195377897979924409600552405020477206035670173035347944304081286444222927400214701220497944295101446132094812506416329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) + ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P02AtanUp - q11EdgeS003G033082P02AtanDown)) = N3.frac (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082P02AtanSeries.lo = N3.frac (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ec34968ad22449
  have hBridge52 : q11EdgeS003G033082P02AtanSeries.hi = N3.frac (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75670812a3896698
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) - ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat))) = q11EdgeS003G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanH0) + ((q11EdgeS003G033082P02AtanDown * q11EdgeS003G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P02AtanUp - q11EdgeS003G033082P02AtanDown)) = q11EdgeS003G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e0ca4a58b57381a : q11EdgeS003G033082P02AtanShifted.lo = N3.frac (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4381e621c6e35dca : q11EdgeS003G033082P02AtanShifted.hi = N3.frac (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanShifted_exact : atanS q11EdgeS003G033082P02AtanReduced = q11EdgeS003G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P02AtanReduced q11EdgeS003G033082P02AtanRatio q11EdgeS003G033082P02AtanIndex q11EdgeS003G033082P02AtanSeries q11EdgeS003G033082P02AtanShifted
    q11EdgeS003G033082P02AtanIndex_exact q11EdgeS003G033082P02AtanRatio_exact q11EdgeS003G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P02AtanSeries.lo = N3.frac (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ec34968ad22449
  have hBridge9 : q11EdgeS003G033082P02AtanSeries.hi = N3.frac (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75670812a3896698
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (613589376049962701117558220930705079310295585952876424521123815971141139405845286173209282567994958362168764260080409638191337725549359391027148615806167423799 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P02AtanSeries.lo) = N3.frac (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (613589376190581864566542090994729901159825371620343583260753226042855745723530905645309377706263492493781440063821804327064981826269749165919672906434347394249 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P02AtanSeries.hi) = N3.frac (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P02AtanShifted.lo = N3.frac (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e0ca4a58b57381a
  have hBridge21 : q11EdgeS003G033082P02AtanShifted.hi = N3.frac (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4381e621c6e35dca
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P02AtanSeries.lo) = q11EdgeS003G033082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P02AtanSeries.hi) = q11EdgeS003G033082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_061f6212d49ca3af : q11EdgeS003G033082P02AtanPositive.lo = N3.frac (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36f8d024cd39e6ca : q11EdgeS003G033082P02AtanPositive.hi = N3.frac (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P02AtanPositive_exact : atanP q11EdgeS003G033082P02AtanMagnitude = q11EdgeS003G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P02AtanMagnitude q11EdgeS003G033082P02AtanReduced q11EdgeS003G033082P02AtanShifted q11EdgeS003G033082P02AtanPositive
    q11EdgeS003G033082P02AtanReduced_exact q11EdgeS003G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02AtanMagnitude = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (2347668527336945731061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750842332511945731060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P02AtanShifted.lo = N3.frac (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e0ca4a58b57381a
  have hBridge24 : q11EdgeS003G033082P02AtanShifted.hi = N3.frac (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4381e621c6e35dca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3670723889301769028148207880257685100865294365440411948745341329745902775341180402820831656425696888641297369770593246621635506063025756526597321124208409411856283074237223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P02AtanShifted.hi) = N3.frac (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3670723889288358539661135061438199614218557313747250125833932798254940766055839213818688474831380792240132993052326128633256413231666880772701114817743697632167696161665003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P02AtanShifted.lo) = N3.frac (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P02AtanPositive.lo = N3.frac (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061f6212d49ca3af
  have hBridge46 : q11EdgeS003G033082P02AtanPositive.hi = N3.frac (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f8d024cd39e6ca
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P02AtanShifted.hi) = q11EdgeS003G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P02AtanShifted.lo) = q11EdgeS003G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P02AtanValue_exact : atanI q11EdgeS003G033082P02AtanArgument = q11EdgeS003G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P02AtanArgument q11EdgeS003G033082P02AtanMagnitude q11EdgeS003G033082P02AtanPositive q11EdgeS003G033082P02AtanValue
    q11EdgeS003G033082P02AtanMagnitude_exact q11EdgeS003G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02AtanArgument = N3.frac (2347668527336945731061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (2347668527336945731061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2347668527336945731061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P02AtanPositive.lo = N3.frac (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061f6212d49ca3af
  have hBridge10 : q11EdgeS003G033082P02AtanPositive.hi = N3.frac (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f8d024cd39e6ca
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1453388454179 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7782284161080768568654552586845392013981632842669680619286722363592550148001768140838469518230957461586001037591105226422131446767715645946110400249703235272957197164899991552 rfl
  have hInt13 : (19490649089158727901824760747607713356064138448491514609142440996926714378843521249787774291274190462845379456227259847788593709396706338880506450854406534731628636657908789127 : Int) * 1099511627776 < ((1453388454179 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6962703832187402484819860402514528367178231253731304724940763603996484537903088391633220612651077814300168031061489113438887685343225107062607952276640956727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P02AtanPositive.lo) = N3.frac (1453388454179) 1099511627776 := root129_rdn_cert (1453388454179 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1453388454181 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7782284274566768818916666152727122050507202676885143853184565352714046544702719884291701858279776615166093286444732865129501941178498400897420300307994560413317128443444330495 rfl
  have hInt17 : (19490649089172138390385558506393539697978247565131476033959648848899681314849999868627862646298030841908902283599937142156403647571328186333707752821425950276360815333112729721 : Int) * 1099511627776 ≤ (1453388454181 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6962703718701402234557746836632798330652661419515841491042920614874988141202136648179988272602258660720075782207861474731517190932442352111298052218349631586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G033082P02AtanPositive.hi) = N3.frac (1453388454181) 1099511627776 := root129_rup_cert (1453388454181 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P02AtanValue.lo = N3.frac (1453388454179) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082P02AtanValue.hi = N3.frac (1453388454181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1453388454179 : Int) * 1099511627776 = (1453388454179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P02AtanPositive.lo) = q11EdgeS003G033082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1453388454181 : Int) * 1099511627776 = (1453388454181 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P02AtanPositive.hi) = q11EdgeS003G033082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P02 : EV := ⟨⟨((-88895942329 : Rat) / 1099511627776), ((-44447971163 : Rat) / 549755813888)⟩, ⟨((680640407829 : Rat) / 1099511627776), ((340320203915 : Rat) / 549755813888)⟩, ⟨((1453388454179 : Rat) / 1099511627776), ((1453388454181 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082P02AtU_exact : edge q11EdgeS003G033082P02U q11EdgeS003G033082Y = q11EdgeS003G033082P02 := by
  refine q11Edge082_exact q11EdgeS003G033082P02U q11EdgeS003G033082Y q11EdgeS003G033082P02LogArgument q11EdgeS003G033082P02AtanArgument q11EdgeS003G033082P02LogValue q11EdgeS003G033082P02AtanValue q11EdgeS003G033082P02
    q11EdgeS003G033082P02LogArgument_exact q11EdgeS003G033082P02AtanArgument_exact q11EdgeS003G033082P02LogValue_exact q11EdgeS003G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P02U = N3.frac (2347668527336945731061) (1304339391976398445000) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (1304339391976398445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304339391976398444999 rfl
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (2347668527336945731061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2347668527336945731061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P02LogValue.lo = N3.frac (680640407829) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G033082P02LogValue.hi = N3.frac (340320203915) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (680640407829 : Int) * (1099511627776 : Int) = (680640407829 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) = N3.frac (680640407829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (340320203915 : Int) * (549755813888 : Int) = (340320203915 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) = N3.frac (340320203915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P02AtanValue.lo = N3.frac (1453388454179) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082P02AtanValue.hi = N3.frac (1453388454181) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((680640407829 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-418871219947 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-418871219947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2347668527336945731061 : Int) * (-418871219947 : Int) * (1434136328044327968035905208320000 : Int) = (-983370780076803377494454840673767 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (-983370780076803377494454840673767) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1453388454179 : Int) * (4481676025138524900112203776 : Int) = (2710688439719504498198984375 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.lo) = N3.frac (2710688439719504498198984375) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-983370780076803377494454840673767 : Int) * 4481676025138524900112203776 + (2710688439719504498198984375 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (-115950479366561938070779840673767 : Int) * 1434136328044327968035905208320000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.lo)) = N3.frac (-115950479366561938070779840673767) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((340320203915 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-209435609973 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-209435609973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2347668527336945731061 : Int) * (-209435609973 : Int) * (717068164022163984017952604160000 : Int) = (-491685390037227854483558947471353 : Int) * 1304339391976398445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (-491685390037227854483558947471353) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1453388454181 : Int) * (4481676025138524900112203776 : Int) = (2710688439723234661916640625 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.hi) = N3.frac (2710688439723234661916640625) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-491685390037227854483558947471353 : Int) * 4481676025138524900112203776 + (2710688439723234661916640625 : Int) * 717068164022163984017952604160000) * (717068164022163984017952604160000 : Int) = (-57975239681510308576896447471353 : Int) * 717068164022163984017952604160000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.hi)) = N3.frac (-57975239681510308576896447471353) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-88895942329 : Int) * 1434136328044327968035905208320000 ≤ (-115950479366561938070779840673767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16386489153137079185964225527808 rfl
  have hInt80 : (-115950479366561938070779840673767 : Int) * 1099511627776 < ((-88895942329 : Int)+1) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417749838891190888849940982792191 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.lo))) = N3.frac (-88895942329) 1099511627776 := root129_rdn_cert (-88895942329 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (717068164022163984017952604160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-88895942326 : Int)-1) * 717068164022163984017952604160000 < (-57975239681510308576896447471353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520918679488997406607804121219071 rfl
  have hInt84 : (-57975239681510308576896447471353 : Int) * 1099511627776 ≤ (-88895942326 : Int) * 717068164022163984017952604160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196149484533166577410148482940928 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.hi))) = N3.frac (-88895942326) 1099511627776 := root129_rup_cert (-88895942326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P02.g.lo = N3.frac (-88895942329) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-88895942329 : Int) * 1099511627776 = (-88895942329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.lo))) = q11EdgeS003G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P02.g.hi = N3.frac (-44447971163) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-88895942326 : Int) * 549755813888 = (-44447971163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P02AtanValue.hi))) = q11EdgeS003G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P02.l.lo = N3.frac (680640407829) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (680640407829 : Int) * 1099511627776 = (680640407829 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.lo) = q11EdgeS003G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P02.l.hi = N3.frac (340320203915) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (340320203915 : Int) * 549755813888 = (340320203915 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P02LogValue.hi) = q11EdgeS003G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P02.a.lo = N3.frac (1453388454179) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1453388454179 : Int) * 1099511627776 = (1453388454179 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082P02AtanValue.lo = q11EdgeS003G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P02.a.hi = N3.frac (1453388454181) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1453388454181 : Int) * 1099511627776 = (1453388454181 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082P02AtanValue.hi = q11EdgeS003G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P02_exact : edge (q11EdgeS003G033082X - pinnedEdge 2) q11EdgeS003G033082Y = q11EdgeS003G033082P02 := by
  rw [q11EdgeS003G033082P02U_exact]
  exact q11EdgeS003G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
