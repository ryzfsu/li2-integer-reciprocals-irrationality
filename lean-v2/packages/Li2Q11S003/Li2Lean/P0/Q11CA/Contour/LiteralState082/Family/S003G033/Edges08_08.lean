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
def q11EdgeS003G033082P08U : Rat := ((1369413983354646897311 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082P08LogArgument : Rat := ((2231496164636529986316896421198318979030721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082P08AtanArgument : Rat := ((27947224150094834639 : Rat) / 12180126425000000000)
theorem q11EdgeS003G033082P08U_exact : q11EdgeS003G033082X - pinnedEdge 8 = q11EdgeS003G033082P08U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (40 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (1369413983354646897311 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 8) = N3.frac (1369413983354646897311) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P08U = N3.frac (1369413983354646897311) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1369413983354646897311 : Int) * 1304339391976398445000 = (1369413983354646897311 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 8) = q11EdgeS003G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P08LogArgument_exact : q11EdgeS003G033082P08U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P08LogArgument := by
  have hBridge1 : q11EdgeS003G033082P08U = N3.frac (1369413983354646897311) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1369413983354646897311 : Int) * (1369413983354646897311 : Int) * (1701301249461360788202647913398418025000000 : Int) = (1875294657807241129536271421198318979030721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082P08U * q11EdgeS003G033082P08U) = N3.frac (1875294657807241129536271421198318979030721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08U ^ 2) = (q11EdgeS003G033082P08U * q11EdgeS003G033082P08U) := pow_two q11EdgeS003G033082P08U
  have hBridge8 : (q11EdgeS003G033082P08U ^ 2) = N3.frac (1875294657807241129536271421198318979030721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1875294657807241129536271421198318979030721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P08U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P08LogArgument = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 = (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P08U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P08AtanArgument_exact : q11EdgeS003G033082P08U / q11EdgeS003G033082Y = q11EdgeS003G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P08U = N3.frac (1369413983354646897311) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1369413983354646897311 : Int) * 260867878395279689 * (12180126425000000000 : Int) = (27947224150094834639 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P08U / q11EdgeS003G033082Y) = N3.frac (27947224150094834639) (12180126425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P08AtanArgument = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hInt10 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27947224150094834639 : Int) * 12180126425000000000 = (27947224150094834639 : Int) * 12180126425000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P08U / q11EdgeS003G033082Y) = q11EdgeS003G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P08LogK : Int := 0
def q11EdgeS003G033082P08LogDown : Rat := ((180270541529 : Rat) / 137438953472)
def q11EdgeS003G033082P08LogUp : Rat := ((1442164332233 : Rat) / 1099511627776)
def q11EdgeS003G033082P08LogY : Rat := ((42831588057 : Rat) / 317709495001)
theorem q11EdgeS003G033082P08LogK_exact : logRed q11EdgeS003G033082P08LogArgument = q11EdgeS003G033082P08LogK := by
  have hBridge1 : q11EdgeS003G033082P08LogArgument = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-152516645847985557000995069678332245200319 : Int) * 2231496164636529986316896421198318979030721 + (200047058309491576450698841284391486877884 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P08LogArgument.num = (2231496164636529986316896421198318979030721 : Int) ∧ q11EdgeS003G033082P08LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (-152516645847985557000995069678332245200319) (200047058309491576450698841284391486877884) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2231496164636529986316896421198318979030721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2231496164636529986316896421198318979030721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2231496164636529986316896421198318979030721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2231496164636529986316896421198318979030721 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P08LogArgument / pow2z (0 : Int)) = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2231496164636529986316896421198318979030721 : Int) * 3 ≤ (4 : Int) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110716503935853193859902389998715162907837 rfl
  have hBridge42 : (q11EdgeS003G033082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt45 : (2 : Int) * 1701301249461360788202647913398418025000000 ≤ (2231496164636529986316896421198318979030721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3291885994986868382545393436798120887092163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2231496164636529986316896421198318979030721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G033082P08LogDown_exact : rdn (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK) = q11EdgeS003G033082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogArgument = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2231496164636529986316896421198318979030721 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK) = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1701301249461360788202647913398418025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1442164332232 : Int) * 1701301249461360788202647913398418025000000 ≤ (2231496164636529986316896421198318979030721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501341843224879523714916359625175620906496 rfl
  have hInt18 : (2231496164636529986316896421198318979030721 : Int) * 1099511627776 < ((1442164332232 : Int)+1) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199959406236481264487731553773242404093503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK)) = N3.frac (1442164332232) 1099511627776 := root129_rdn_cert (1442164332232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P08LogDown = N3.frac (180270541529) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442164332232 : Int) * 137438953472 = (180270541529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK)) = q11EdgeS003G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P08LogUp_exact : rup (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK) = q11EdgeS003G033082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogArgument = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2231496164636529986316896421198318979030721 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (2231496164636529986316896421198318979030721 : Int) * 1701301249461360788202647913398418025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK) = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1701301249461360788202647913398418025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1442164332233 : Int)-1) * 1701301249461360788202647913398418025000000 < (2231496164636529986316896421198318979030721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501341843224879523714916359625175620906495 rfl
  have hInt18 : (2231496164636529986316896421198318979030721 : Int) * 1099511627776 ≤ (1442164332233 : Int) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199959406236481264487731553773242404093504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK)) = N3.frac (1442164332233) 1099511627776 := root129_rup_cert (1442164332233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P08LogUp = N3.frac (1442164332233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442164332233 : Int) * 1099511627776 = (1442164332233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P08LogArgument / pow2z q11EdgeS003G033082P08LogK)) = q11EdgeS003G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P08LogY_exact : logCoordinate q11EdgeS003G033082P08LogDown = q11EdgeS003G033082P08LogY := by
  have hBridge1 : q11EdgeS003G033082P08LogDown = N3.frac (180270541529) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((180270541529 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (42831588057 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P08LogDown - (1 : Rat)) = N3.frac (42831588057) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((180270541529 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (317709495001 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P08LogDown + (1 : Rat)) = N3.frac (317709495001) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42831588057 : Int) * 137438953472 * (317709495001 : Int) = (42831588057 : Int) * 137438953472 * (317709495001 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P08LogDown - (1 : Rat)) / (q11EdgeS003G033082P08LogDown + (1 : Rat))) = N3.frac (42831588057) (317709495001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P08LogDown = ((q11EdgeS003G033082P08LogDown - (1 : Rat)) / (q11EdgeS003G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P08LogDown = N3.frac (42831588057) (317709495001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt23 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42831588057 : Int) * 317709495001 = (42831588057 : Int) * 317709495001 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P08LogDown = q11EdgeS003G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P08LogH0 : Rat := ((4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092 : Rat) / 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385)
def q11EdgeS003G033082P08LogH1 : Rat := ((40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129 : Rat) / 119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155)
def q11EdgeS003G033082P08LogH2 : Rat := ((80233074929730733848698698504302692749098834798864098436290807762694752 : Rat) / 395951411099463249590223280550849306791918711238533698526366678308450385)
def q11EdgeS003G033082P08LogH3 : Rat := ((113684073872266166404433887198636407715172777815 : Rat) / 784533516756070189273287688726757111976074460077)
def q11EdgeS003G033082P08LogH4 : Rat := ((1126843459771055789207252 : Rat) / 9992992998165253955010099)
def q11EdgeS003G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P08LogP1 : Rat := ((1834544935484545035249 : Rat) / 100939323213790443990001)
def q11EdgeS003G033082P08LogP2 : Rat := ((3365555120311993505625682718814454652492001 : Rat) / 10188746970858054406146593360087754700987980001)
def q11EdgeS003G033082P08LogP3 : Rat := ((6174262101062446329902517566778942500304025647647383670235543249 : Rat) / 1028445223634969479455125404028180017641347301918269346821731631970001)
def q11EdgeS003G033082P08LogP4 : Rat := ((11326961267858277080627870503155619285717730617202360678888227698843302110719368984001 : Rat) / 103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001)
def q11EdgeS003G033082P08LogP5 : Rat := ((20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249 : Rat) / 10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001)
def q11EdgeS003G033082P08LogP6 : Rat := ((38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001 : Rat) / 1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001)
theorem q11EdgeS003G033082P08LogH6_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 6 0 = q11EdgeS003G033082P08LogH6 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P08LogH5_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 5 1 = q11EdgeS003G033082P08LogH5 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 100939323213790443990001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH6)) = q11EdgeS003G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 5 0 q11EdgeS003G033082P08LogH6 q11EdgeS003G033082P08LogH5 q11EdgeS003G033082P08LogH6_exact hBridge32
theorem q11EdgeS003G033082P08LogH4_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 4 2 = q11EdgeS003G033082P08LogH4 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH4 = N3.frac (1126843459771055789207252) (9992992998165253955010099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1110332555351694883890011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (1 : Int) * (1110332555351694883890011 : Int) = (1834544935484545035249 : Int) * 100939323213790443990001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH5) = N3.frac (1834544935484545035249) (1110332555351694883890011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1110332555351694883890011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9992992998165253955010099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1110332555351694883890011 + (1834544935484545035249 : Int) * 9) * (9992992998165253955010099 : Int) = (1126843459771055789207252 : Int) * 9 * 1110332555351694883890011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH5)) = N3.frac (1126843459771055789207252) (9992992998165253955010099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9992992998165253955010099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9992992998165253955010099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1126843459771055789207252 : Int) * 9992992998165253955010099 = (1126843459771055789207252 : Int) * 9992992998165253955010099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH5)) = q11EdgeS003G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 4 1 q11EdgeS003G033082P08LogH5 q11EdgeS003G033082P08LogH4 q11EdgeS003G033082P08LogH5_exact hBridge32
theorem q11EdgeS003G033082P08LogH3_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 3 3 = q11EdgeS003G033082P08LogH3 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH3 = N3.frac (113684073872266166404433887198636407715172777815) (784533516756070189273287688726757111976074460077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH4 = N3.frac (1126843459771055789207252) (9992992998165253955010099) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9992992998165253955010099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112076216679438598467612526960965301710867780011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (1126843459771055789207252 : Int) * (112076216679438598467612526960965301710867780011 : Int) = (229693884689652562403051462524443714900713972 : Int) * 100939323213790443990001 * 9992992998165253955010099 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH4) = N3.frac (229693884689652562403051462524443714900713972) (112076216679438598467612526960965301710867780011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112076216679438598467612526960965301710867780011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (784533516756070189273287688726757111976074460077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112076216679438598467612526960965301710867780011 + (229693884689652562403051462524443714900713972 : Int) * 7) * (784533516756070189273287688726757111976074460077 : Int) = (113684073872266166404433887198636407715172777815 : Int) * 7 * 112076216679438598467612526960965301710867780011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH4)) = N3.frac (113684073872266166404433887198636407715172777815) (784533516756070189273287688726757111976074460077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (784533516756070189273287688726757111976074460077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (784533516756070189273287688726757111976074460077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113684073872266166404433887198636407715172777815 : Int) * 784533516756070189273287688726757111976074460077 = (113684073872266166404433887198636407715172777815 : Int) * 784533516756070189273287688726757111976074460077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH4)) = q11EdgeS003G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 3 2 q11EdgeS003G033082P08LogH4 q11EdgeS003G033082P08LogH3 q11EdgeS003G033082P08LogH4_exact hBridge32
theorem q11EdgeS003G033082P08LogH2_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 2 4 = q11EdgeS003G033082P08LogH2 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH2 = N3.frac (80233074929730733848698698504302692749098834798864098436290807762694752) (395951411099463249590223280550849306791918711238533698526366678308450385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH3 = N3.frac (113684073872266166404433887198636407715172777815) (784533516756070189273287688726757111976074460077) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (784533516756070189273287688726757111976074460077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79190282219892649918044656110169861358383742247706739705273335661690077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (113684073872266166404433887198636407715172777815 : Int) * (79190282219892649918044656110169861358383742247706739705273335661690077 : Int) = (208558541967616786130808478826566278143018510231471746203494420200935 : Int) * 100939323213790443990001 * 784533516756070189273287688726757111976074460077 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH3) = N3.frac (208558541967616786130808478826566278143018510231471746203494420200935) (79190282219892649918044656110169861358383742247706739705273335661690077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79190282219892649918044656110169861358383742247706739705273335661690077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395951411099463249590223280550849306791918711238533698526366678308450385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79190282219892649918044656110169861358383742247706739705273335661690077 + (208558541967616786130808478826566278143018510231471746203494420200935 : Int) * 5) * (395951411099463249590223280550849306791918711238533698526366678308450385 : Int) = (80233074929730733848698698504302692749098834798864098436290807762694752 : Int) * 5 * 79190282219892649918044656110169861358383742247706739705273335661690077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH3)) = N3.frac (80233074929730733848698698504302692749098834798864098436290807762694752) (395951411099463249590223280550849306791918711238533698526366678308450385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395951411099463249590223280550849306791918711238533698526366678308450385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395951411099463249590223280550849306791918711238533698526366678308450385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80233074929730733848698698504302692749098834798864098436290807762694752 : Int) * 395951411099463249590223280550849306791918711238533698526366678308450385 = (80233074929730733848698698504302692749098834798864098436290807762694752 : Int) * 395951411099463249590223280550849306791918711238533698526366678308450385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH3)) = q11EdgeS003G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 2 3 q11EdgeS003G033082P08LogH3 q11EdgeS003G033082P08LogH2 q11EdgeS003G033082P08LogH3_exact hBridge32
theorem q11EdgeS003G033082P08LogH1_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 1 5 = q11EdgeS003G033082P08LogH1 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH1 = N3.frac (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129) (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH2 = N3.frac (80233074929730733848698698504302692749098834798864098436290807762694752) (395951411099463249590223280550849306791918711238533698526366678308450385) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395951411099463249590223280550849306791918711238533698526366678308450385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (80233074929730733848698698504302692749098834798864098436290807762694752 : Int) * (39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385 : Int) = (147191181270689536815925290312956928989268265030935587160239153970083474460870731435067313248 : Int) * 100939323213790443990001 * 395951411099463249590223280550849306791918711238533698526366678308450385 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH2) = N3.frac (147191181270689536815925290312956928989268265030935587160239153970083474460870731435067313248) (39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385 + (147191181270689536815925290312956928989268265030935587160239153970083474460870731435067313248 : Int) * 3) * (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 : Int) = (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129 : Int) * 3 * 39967067461925134054438823489634916278045571877358657710919064281453746451792991344714744600385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH2)) = N3.frac (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129) (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129 : Int) * 119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 = (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129 : Int) * 119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH2)) = q11EdgeS003G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 1 4 q11EdgeS003G033082P08LogH2 q11EdgeS003G033082P08LogH1 q11EdgeS003G033082P08LogH2_exact hBridge32
theorem q11EdgeS003G033082P08LogH0_exact : hsum (q11EdgeS003G033082P08LogY ^ 2) 0 6 = q11EdgeS003G033082P08LogH0 := by
  have hBridge1 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt2 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge6 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge8 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P08LogH0 = N3.frac (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092) (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P08LogH1 = N3.frac (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129) (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155) := rfl
  have hInt19 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834544935484545035249 : Int) * (40408641005737202664886599360573787065013376672451464472399781743363996875175603539019946540129 : Int) * (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) = (24710489235629432490141777627601004591881924131991771678527658690804837920389148415265535486347900113271967299335707 : Int) * 100939323213790443990001 * 119901202385775402163316470468904748834136715632075973132757192844361239355378974034144233801155 := rfl
  have hBridge23 : ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH1) = N3.frac (24710489235629432490141777627601004591881924131991771678527658690804837920389148415265535486347900113271967299335707) (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 + (24710489235629432490141777627601004591881924131991771678527658690804837920389148415265535486347900113271967299335707 : Int) * 1) * (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) = (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092 : Int) * 1 * 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH1)) = N3.frac (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092) (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092 : Int) * 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 = (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092 : Int) * 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P08LogY ^ 2) * q11EdgeS003G033082P08LogH1)) = q11EdgeS003G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 0 5 q11EdgeS003G033082P08LogH1 q11EdgeS003G033082P08LogH0 q11EdgeS003G033082P08LogH1_exact hBridge32
theorem q11EdgeS003G033082P08LogP0_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P08LogP0 := by
  have hBridge1 : q11EdgeS003G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P08LogP1_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P08LogP1 := by
  have hBridge1 : q11EdgeS003G033082P08LogP1 = N3.frac (1834544935484545035249) (100939323213790443990001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1834544935484545035249 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 1 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP0 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1834544935484545035249 : Int) * 100939323213790443990001 = (1834544935484545035249 : Int) * 100939323213790443990001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP0 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 0 q11EdgeS003G033082P08LogP0 q11EdgeS003G033082P08LogP1 q11EdgeS003G033082P08LogP0_exact hBridge19
theorem q11EdgeS003G033082P08LogP2_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P08LogP2 := by
  have hBridge1 : q11EdgeS003G033082P08LogP2 = N3.frac (3365555120311993505625682718814454652492001) (10188746970858054406146593360087754700987980001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP1 = N3.frac (1834544935484545035249) (100939323213790443990001) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10188746970858054406146593360087754700987980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1834544935484545035249 : Int) * (1834544935484545035249 : Int) * (10188746970858054406146593360087754700987980001 : Int) = (3365555120311993505625682718814454652492001 : Int) * 100939323213790443990001 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP1 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (3365555120311993505625682718814454652492001) (10188746970858054406146593360087754700987980001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10188746970858054406146593360087754700987980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10188746970858054406146593360087754700987980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3365555120311993505625682718814454652492001 : Int) * 10188746970858054406146593360087754700987980001 = (3365555120311993505625682718814454652492001 : Int) * 10188746970858054406146593360087754700987980001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP1 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 1 q11EdgeS003G033082P08LogP1 q11EdgeS003G033082P08LogP2 q11EdgeS003G033082P08LogP1_exact hBridge19
theorem q11EdgeS003G033082P08LogP3_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P08LogP3 := by
  have hBridge1 : q11EdgeS003G033082P08LogP3 = N3.frac (6174262101062446329902517566778942500304025647647383670235543249) (1028445223634969479455125404028180017641347301918269346821731631970001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP2 = N3.frac (3365555120311993505625682718814454652492001) (10188746970858054406146593360087754700987980001) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (10188746970858054406146593360087754700987980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1028445223634969479455125404028180017641347301918269346821731631970001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3365555120311993505625682718814454652492001 : Int) * (1834544935484545035249 : Int) * (1028445223634969479455125404028180017641347301918269346821731631970001 : Int) = (6174262101062446329902517566778942500304025647647383670235543249 : Int) * 10188746970858054406146593360087754700987980001 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP2 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (6174262101062446329902517566778942500304025647647383670235543249) (1028445223634969479455125404028180017641347301918269346821731631970001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028445223634969479455125404028180017641347301918269346821731631970001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1028445223634969479455125404028180017641347301918269346821731631970001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6174262101062446329902517566778942500304025647647383670235543249 : Int) * 1028445223634969479455125404028180017641347301918269346821731631970001 = (6174262101062446329902517566778942500304025647647383670235543249 : Int) * 1028445223634969479455125404028180017641347301918269346821731631970001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP2 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 2 q11EdgeS003G033082P08LogP2 q11EdgeS003G033082P08LogP3 q11EdgeS003G033082P08LogP2_exact hBridge19
theorem q11EdgeS003G033082P08LogP4_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P08LogP4 := by
  have hBridge1 : q11EdgeS003G033082P08LogP4 = N3.frac (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001) (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP3 = N3.frac (6174262101062446329902517566778942500304025647647383670235543249) (1028445223634969479455125404028180017641347301918269346821731631970001) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (1028445223634969479455125404028180017641347301918269346821731631970001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6174262101062446329902517566778942500304025647647383670235543249 : Int) * (1834544935484545035249 : Int) * (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 : Int) = (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001 : Int) * 1028445223634969479455125404028180017641347301918269346821731631970001 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP3 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001) (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001 : Int) * 103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 = (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001 : Int) * 103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP3 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 3 q11EdgeS003G033082P08LogP3 q11EdgeS003G033082P08LogP4 q11EdgeS003G033082P08LogP3_exact hBridge19
theorem q11EdgeS003G033082P08LogP5_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P08LogP5 := by
  have hBridge1 : q11EdgeS003G033082P08LogP5 = N3.frac (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249) (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP4 = N3.frac (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001) (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11326961267858277080627870503155619285717730617202360678888227698843302110719368984001 : Int) * (1834544935484545035249 : Int) * (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 : Int) = (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249 : Int) * 103810564836169179362178762310740042280637849032100409638750816315464276498163613882375960001 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP4 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249) (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249 : Int) * 10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 = (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249 : Int) * 10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP4 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 4 q11EdgeS003G033082P08LogP4 q11EdgeS003G033082P08LogP5 q11EdgeS003G033082P08LogP4_exact hBridge19
theorem q11EdgeS003G033082P08LogP6_exact : (q11EdgeS003G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P08LogP6 := by
  have hBridge1 : q11EdgeS003G033082P08LogP6 = N3.frac (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001) (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001) := rfl
  have hBridge2 : q11EdgeS003G033082P08LogP5 = N3.frac (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249) (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001) := rfl
  have hBridge3 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hInt4 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge8 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge10 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge9.trans hBridge8
  have hInt11 : (10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20779819428379003362890893050169283205405127456013536637674163936957593106362193553761203330034801862051249 : Int) * (1834544935484545035249 : Int) * (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 : Int) = (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001 : Int) * 10478568157004229625461290349782994274140114652887669281971800941358763129877128254863267929828601611330153219950001 * 100939323213790443990001 := rfl
  have hBridge15 : (q11EdgeS003G033082P08LogP5 * (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001) (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001 : Int) * 1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 = (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001 : Int) * 1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 := rfl
  have hBridge19 : (q11EdgeS003G033082P08LogP5 * (q11EdgeS003G033082P08LogY ^ 2)) = q11EdgeS003G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08LogY ^ 2) 5 q11EdgeS003G033082P08LogP5 q11EdgeS003G033082P08LogP6 q11EdgeS003G033082P08LogP5_exact hBridge19
def q11EdgeS003G033082P08LogPositive : QI := ⟨((298274290863 : Rat) / 1099511627776), ((298274290887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082P08LogPositive_exact : logPos q11EdgeS003G033082P08LogArgument q11EdgeS003G033082P08LogK = q11EdgeS003G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P08LogArgument q11EdgeS003G033082P08LogK q11EdgeS003G033082P08LogDown q11EdgeS003G033082P08LogUp q11EdgeS003G033082P08LogY q11EdgeS003G033082P08LogH0 q11EdgeS003G033082P08LogP6 q11EdgeS003G033082P08LogPositive
    q11EdgeS003G033082P08LogDown_exact q11EdgeS003G033082P08LogUp_exact q11EdgeS003G033082P08LogY_exact q11EdgeS003G033082P08LogH0_exact q11EdgeS003G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08LogDown = N3.frac (180270541529) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G033082P08LogUp = N3.frac (1442164332233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P08LogY = N3.frac (42831588057) (317709495001) := rfl
  have hBridge7 : q11EdgeS003G033082P08LogH0 = N3.frac (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092) (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385) := rfl
  have hBridge8 : q11EdgeS003G033082P08LogP6 = N3.frac (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001) (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (180270541529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180270541528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (317709495001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317709495000 rfl
  have hInt15 : (0 : Int) * 317709495001 ≤ (42831588057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42831588057 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42831588057 : Int) * (4058959229682257838292738562294053800135826065493744445237671021113928642923083526537623688470359520475380956980086092 : Int) * (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) = (173851669665908514731413898274577345268013112684631164388851920634438340898574561944862325336247339435689573959513486244939003244 : Int) * 317709495001 * 4034248740446628405802596784666452795543944141361752673559143362423123805002694378122358152984011620362108989680750385 := rfl
  have hBridge21 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0) = N3.frac (173851669665908514731413898274577345268013112684631164388851920634438340898574561944862325336247339435689573959513486244939003244) (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (173851669665908514731413898274577345268013112684631164388851920634438340898574561944862325336247339435689573959513486244939003244 : Int) * (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) = (347703339331817029462827796549154690536026225369262328777703841268876681797149123889724650672494678871379147919026972489878006488 : Int) * 1 * 1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) = N3.frac (347703339331817029462827796549154690536026225369262328777703841268876681797149123889724650672494678871379147919026972489878006488) (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (336041198794736900299542786749727991034411108377121267710501078855352806826898668949751405307901589472790065934430762042446026410184478744472173435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42831588057 : Int) * (38121512492616054217131214018218216708591905653639160120581484438028192449277400025082734250288661973835056812018168282149476001 : Int) * (336041198794736900299542786749727991034411108377121267710501078855352806826898668949751405307901589472790065934430762042446026410184478744472173435001 : Int) = (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 317709495001 * 1057699578017582385196026969116966315612613787515254002474763383615204964029430294444684364921032357273014561863055894758773169544163940001 := rfl
  have hBridge31 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) = N3.frac (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057) (336041198794736900299542786749727991034411108377121267710501078855352806826898668949751405307901589472790065934430762042446026410184478744472173435001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (317709495001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42831588057 : Int) * (42831588057 : Int) * (100939323213790443990001 : Int) = (1834544935484545035249 : Int) * 317709495001 * 317709495001 := rfl
  have hBridge36 : (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) = N3.frac (1834544935484545035249) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082P08LogY ^ 2) = (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogY) := pow_two q11EdgeS003G033082P08LogY
  have hBridge38 : (q11EdgeS003G033082P08LogY ^ 2) = N3.frac (1834544935484545035249) (100939323213790443990001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 100939323213790443990001 - (1834544935484545035249 : Int) * 1) * (100939323213790443990001 : Int) = (99104778278305898954752 : Int) * 1 * 100939323213790443990001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2)) = N3.frac (99104778278305898954752) (100939323213790443990001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (336041198794736900299542786749727991034411108377121267710501078855352806826898668949751405307901589472790065934430762042446026410184478744472173435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (100939323213790443990001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (329933740772085771390105185548089164473068872454211904122685589066792212114722213722170378926530524078265772557838691779108655884401005310033371594752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99104778278305898954752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 100939323213790443990001 * (329933740772085771390105185548089164473068872454211904122685589066792212114722213722170378926530524078265772557838691779108655884401005310033371594752 : Int) = (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 336041198794736900299542786749727991034411108377121267710501078855352806826898668949751405307901589472790065934430762042446026410184478744472173435001 * (99104778278305898954752 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))) = N3.frac (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057) (329933740772085771390105185548089164473068872454211904122685589066792212114722213722170378926530524078265772557838691779108655884401005310033371594752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (329933740772085771390105185548089164473068872454211904122685589066792212114722213722170378926530524078265772557838691779108655884401005310033371594752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * (164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 : Int) = (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 1 * 329933740772085771390105185548089164473068872454211904122685589066792212114722213722170378926530524078265772557838691779108655884401005310033371594752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2)))) = N3.frac (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057) (164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G033082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G033082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G033082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1442164332233 : Int) * 137438953472 - (180270541529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1442164332232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (180270541529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1442164332232 : Int) = (1 : Int) * 1099511627776 * (180270541529 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) / q11EdgeS003G033082P08LogDown) = N3.frac (1) (1442164332232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((347703339331817029462827796549154690536026225369262328777703841268876681797149123889724650672494678871379147919026972489878006488 : Int) * 164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 - (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385) * (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) = (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543 : Int) * 1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 * 164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) = N3.frac (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543) (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543 : Int) * 1 + (0 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) * (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) = (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogK : Rat) * L2.lo)) = N3.frac (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543) (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((347703339331817029462827796549154690536026225369262328777703841268876681797149123889724650672494678871379147919026972489878006488 : Int) * 164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 + (1632804919193510088492941791144626351195562915481281829208208588751179684339767465194345140751568703001023665837553870660729702573239720057 : Int) * 1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385) * (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) = (17229531176181772625811263893724213462040252029629356831896491139496819659887997775442834698729786912107677046020779104601500329744098039865033629437433 : Int) * 1281719130035718634000644722550805057898271196255794998372737042981611783772307628317596151371805433132361375866793525029086325385 * 164966870386042885695052592774044582236534436227105952061342794533396106057361106861085189463265262039132886278919345889554327942200502655016685797376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) = N3.frac (17229531176181772625811263893724213462040252029629356831896491139496819659887997775442834698729786912107677046020779104601500329744098039865033629437433) (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1442164332232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17229531176181772625811263893724213462040252029629356831896491139496819659887997775442834698729786912107677046020779104601500329744098039865033629437433 : Int) * 1442164332232 + (1 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) * (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) = (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 * 1442164332232 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) / q11EdgeS003G033082P08LogDown)) = N3.frac (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113) (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113 : Int) * 1 + (0 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) * (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Int) = (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) / q11EdgeS003G033082P08LogDown)) + ((q11EdgeS003G033082P08LogK : Rat) * L2.hi)) = N3.frac (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113) (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (298274290863 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 ≤ (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48718842860438964783911275967103869986525405116739489895955465348935722049559557028942917961655037673730646361452826416253028968326093122028676461887488 rfl
  have hInt114 : (17229531174924512838032261125584648282858889739208773386975904131006499046549589418501213750530141153728969144709990881906583849335336168883639044993543 : Int) * 1099511627776 < ((298274290863 : Int)+1) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14793402238187546208683972250903294174540352830696301647661510546421778782524469112574879981702088211335514855931121751225387289421100400152747570102271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogK : Rat) * L2.lo))) = N3.frac (298274290863) 1099511627776 := root129_rdn_cert (298274290863 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((298274290887 : Int)-1) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 < (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18730941071297001679168859845428103252967005567886064396799692474068342657724121376663532313874010693198593409323428873102110218752289445309063079395327 rfl
  have hInt118 : (17229531176225812159780551756483337963850417641006512522159350636844749890428907926968196976922390103879496004995007960190311864483173905595348746309113 : Int) * 1099511627776 ≤ (298274290887 : Int) * 63512245098626510992595248218007164161065757947435791543616975895357500832084026141517797943357125885066161217383948167478416257747193522181424031989760 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44781304027329509313426388372579060908098752379549727146817283421289158174359904764854265629483115191867567808060519294376306038994904076872360952594432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) / q11EdgeS003G033082P08LogDown)) + ((q11EdgeS003G033082P08LogK : Rat) * L2.hi))) = N3.frac (298274290887) 1099511627776 := root129_rup_cert (298274290887 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082P08LogPositive.lo = N3.frac (298274290863) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G033082P08LogPositive.hi = N3.frac (298274290887) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (298274290863 : Int) * 1099511627776 = (298274290863 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogK : Rat) * L2.lo))) = q11EdgeS003G033082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (298274290887 : Int) * 1099511627776 = (298274290887 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P08LogY * q11EdgeS003G033082P08LogP6) / ((1 : Rat) - (q11EdgeS003G033082P08LogY ^ 2))))) + ((q11EdgeS003G033082P08LogUp - q11EdgeS003G033082P08LogDown) / q11EdgeS003G033082P08LogDown)) + ((q11EdgeS003G033082P08LogK : Rat) * L2.hi))) = q11EdgeS003G033082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082P08LogValue : QI := ⟨((298274290863 : Rat) / 1099511627776), ((298274290887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082P08LogValue_exact : logI q11EdgeS003G033082P08LogArgument = q11EdgeS003G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P08LogArgument q11EdgeS003G033082P08LogK q11EdgeS003G033082P08LogPositive q11EdgeS003G033082P08LogValue q11EdgeS003G033082P08LogK_exact q11EdgeS003G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08LogArgument = N3.frac (2231496164636529986316896421198318979030721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (2231496164636529986316896421198318979030721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231496164636529986316896421198318979030720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P08LogPositive.lo = N3.frac (298274290863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082P08LogPositive.hi = N3.frac (298274290887) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G033082P08LogValue.lo = N3.frac (298274290863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082P08LogValue.hi = N3.frac (298274290887) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (298274290863 : Int) * 1099511627776 = (298274290863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082P08LogPositive.lo = q11EdgeS003G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (298274290887 : Int) * 1099511627776 = (298274290887 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G033082P08LogPositive.hi = q11EdgeS003G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P08AtanMagnitude : Rat := ((27947224150094834639 : Rat) / 12180126425000000000)
def q11EdgeS003G033082P08AtanReduced : Rat := ((12180126425000000000 : Rat) / 27947224150094834639)
def q11EdgeS003G033082P08AtanRatio : Rat := ((-3586971300094834639 : Rat) / 68074574725189669278)
def q11EdgeS003G033082P08AtanDown : Rat := ((-57935237479 : Rat) / 1099511627776)
def q11EdgeS003G033082P08AtanUp : Rat := ((-28967618739 : Rat) / 549755813888)
def q11EdgeS003G033082P08AtanIndex : Nat := 2
theorem q11EdgeS003G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P08AtanArgument = q11EdgeS003G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P08AtanArgument = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12180126425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12180126424999999999 rfl
  have hInt5 : (0 : Int) * 12180126425000000000 ≤ (27947224150094834639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27947224150094834639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P08AtanMagnitude = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hInt8 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27947224150094834639 : Int) * 12180126425000000000 = (27947224150094834639 : Int) * 12180126425000000000 := rfl
  have hBridge11 : q11EdgeS003G033082P08AtanArgument = q11EdgeS003G033082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P08AtanMagnitude = q11EdgeS003G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P08AtanMagnitude = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12180126425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12180126424999999999 rfl
  have hInt5 : (1 : Int) * 12180126425000000000 < (27947224150094834639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15767097725094834638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12180126425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12180126425000000000 * (27947224150094834639 : Int) = (12180126425000000000 : Int) * 1 * (27947224150094834639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P08AtanMagnitude) = N3.frac (12180126425000000000) (27947224150094834639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P08AtanReduced = N3.frac (12180126425000000000) (27947224150094834639) := rfl
  have hInt14 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12180126425000000000 : Int) * 27947224150094834639 = (12180126425000000000 : Int) * 27947224150094834639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P08AtanMagnitude) = q11EdgeS003G033082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P08AtanIndex_exact : atIdx q11EdgeS003G033082P08AtanReduced = q11EdgeS003G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P08AtanReduced = N3.frac (12180126425000000000) (27947224150094834639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27947224150094834639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27947224150094834638 rfl
  have hInt12 : (1 : Int) * 27947224150094834639 ≤ (12180126425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69493787249905165361 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (27947224150094834639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27947224150094834638 rfl
  have hInt24 : (3 : Int) * 27947224150094834639 ≤ (12180126425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13599338949715496083 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (27947224150094834639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27947224150094834638 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (12180126425000000000 : Int) * 8 < (5 : Int) * 27947224150094834639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42295109350474173194 rfl
  have hBridge37 : q11EdgeS003G033082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G033082P08AtanIndex]
theorem q11EdgeS003G033082P08AtanRatio_exact : (q11EdgeS003G033082P08AtanReduced - (q11EdgeS003G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P08AtanReduced * ((q11EdgeS003G033082P08AtanIndex : Rat) / 4)) = q11EdgeS003G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P08AtanReduced = N3.frac (12180126425000000000) (27947224150094834639) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G033082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G033082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55894448300189669278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12180126425000000000 : Int) * 2 - (1 : Int) * 27947224150094834639) * (55894448300189669278 : Int) = (-3586971300094834639 : Int) * 27947224150094834639 * 2 := rfl
  have hBridge16 : (q11EdgeS003G033082P08AtanReduced - ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3586971300094834639) (55894448300189669278) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12180126425000000000 : Int) * (1 : Int) * (27947224150094834639 : Int) = (6090063212500000000 : Int) * 27947224150094834639 * 2 := rfl
  have hBridge22 : (q11EdgeS003G033082P08AtanReduced * ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (6090063212500000000) (27947224150094834639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27947224150094834639 + (6090063212500000000 : Int) * 1) * (27947224150094834639 : Int) = (34037287362594834639 : Int) * 1 * 27947224150094834639 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P08AtanReduced * ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34037287362594834639) (27947224150094834639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55894448300189669278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27947224150094834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68074574725189669278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34037287362594834639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3586971300094834639 : Int) * 27947224150094834639 * (68074574725189669278 : Int) = (-3586971300094834639 : Int) * 55894448300189669278 * (34037287362594834639 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P08AtanReduced - ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P08AtanReduced * ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3586971300094834639) (68074574725189669278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P08AtanRatio = N3.frac (-3586971300094834639) (68074574725189669278) := rfl
  have hInt35 : (68074574725189669278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (68074574725189669278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3586971300094834639 : Int) * 68074574725189669278 = (-3586971300094834639 : Int) * 68074574725189669278 := rfl
  have hBridge38 : ((q11EdgeS003G033082P08AtanReduced - ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P08AtanReduced * ((q11EdgeS003G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P08AtanDown_exact : rdn q11EdgeS003G033082P08AtanRatio = q11EdgeS003G033082P08AtanDown := by
  have hBridge1 : q11EdgeS003G033082P08AtanRatio = N3.frac (-3586971300094834639) (68074574725189669278) := rfl
  have hInt2 : 0 < (68074574725189669278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57935237479 : Int) * 68074574725189669278 ≤ (-3586971300094834639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32728035841961137298 rfl
  have hInt4 : (-3586971300094834639 : Int) * 1099511627776 < ((-57935237479 : Int)+1) * 68074574725189669278 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35346538883228531979 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P08AtanRatio) = N3.frac (-57935237479) 1099511627776 := root129_rdn_cert (-57935237479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57935237479 : Int) * 1099511627776 = (-57935237479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P08AtanRatio) = q11EdgeS003G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P08AtanUp_exact : rup q11EdgeS003G033082P08AtanRatio = q11EdgeS003G033082P08AtanUp := by
  have hBridge1 : q11EdgeS003G033082P08AtanRatio = N3.frac (-3586971300094834639) (68074574725189669278) := rfl
  have hInt2 : 0 < (68074574725189669278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57935237478 : Int)-1) * 68074574725189669278 < (-3586971300094834639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32728035841961137297 rfl
  have hInt4 : (-3586971300094834639 : Int) * 1099511627776 ≤ (-57935237478 : Int) * 68074574725189669278 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35346538883228531980 rfl
  have hBridge5 : (rup q11EdgeS003G033082P08AtanRatio) = N3.frac (-57935237478) 1099511627776 := root129_rup_cert (-57935237478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P08AtanUp = N3.frac (-28967618739) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57935237478 : Int) * 549755813888 = (-28967618739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P08AtanRatio) = q11EdgeS003G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P08AtanH0 : Rat := ((1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G033082P08AtanH1 : Rat := ((351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G033082P08AtanH2 : Rat := ((174571716586675025850937184798026755680542429468850205910770521675254856899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G033082P08AtanH3 : Rat := ((144376925142274532314024535195734588999481979238495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082P08AtanH4 : Rat := ((13267975590085187785288967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P08AtanP1 : Rat := ((3356491741748126275441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P08AtanP2 : Rat := ((11266036812423370411045308189567222999744481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P08AtanP3 : Rat := ((37814359523129427139516844177921297986306496903323730865225591121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P08AtanP4 : Rat := ((126923585458878536616075269432047490542148314138771951046980263725148945492591289959361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P08AtanP5 : Rat := ((426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P08AtanP6 : Rat := ((1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P08AtanH6_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 6 0 = q11EdgeS003G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P08AtanH5_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 5 1 = q11EdgeS003G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3356491741748126275441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH6)) = q11EdgeS003G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 5 0 q11EdgeS003G033082P08AtanH6 q11EdgeS003G033082P08AtanH5 q11EdgeS003G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b296f1734327fcb0 : q11EdgeS003G033082P08AtanH4 = N3.frac (13267975590085187785288967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanH4_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 4 2 = q11EdgeS003G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH4 = N3.frac (13267975590085187785288967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b296f1734327fcb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3356491741748126275441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3356491741748126275441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH5) = N3.frac (-3356491741748126275441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3356491741748126275441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267975590085187785288967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH5)) = N3.frac (13267975590085187785288967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267975590085187785288967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267975590085187785288967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH5)) = q11EdgeS003G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 4 1 q11EdgeS003G033082P08AtanH5 q11EdgeS003G033082P08AtanH4 q11EdgeS003G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_232294ff1c761b62 : q11EdgeS003G033082P08AtanH3 = N3.frac (144376925142274532314024535195734588999481979238495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanH3_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 3 3 = q11EdgeS003G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH3 = N3.frac (144376925142274532314024535195734588999481979238495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_232294ff1c761b62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH4 = N3.frac (13267975590085187785288967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b296f1734327fcb0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3356491741748126275441 : Int) * (13267975590085187785288967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-44533850497836655448609034739632849493620359447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH4) = N3.frac (-44533850497836655448609034739632849493620359447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-44533850497836655448609034739632849493620359447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144376925142274532314024535195734588999481979238495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH4)) = N3.frac (144376925142274532314024535195734588999481979238495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144376925142274532314024535195734588999481979238495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144376925142274532314024535195734588999481979238495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH4)) = q11EdgeS003G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 3 2 q11EdgeS003G033082P08AtanH4 q11EdgeS003G033082P08AtanH3 q11EdgeS003G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e55521c58f5272e : q11EdgeS003G033082P08AtanH2 = N3.frac (174571716586675025850937184798026755680542429468850205910770521675254856899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanH2_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 2 4 = q11EdgeS003G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH2 = N3.frac (174571716586675025850937184798026755680542429468850205910770521675254856899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e55521c58f5272e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH3 = N3.frac (144376925142274532314024535195734588999481979238495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_232294ff1c761b62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3356491741748126275441 : Int) * (144376925142274532314024535195734588999481979238495 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-69228565277004555561853555104435477275695264367214188653698450542900185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH3) = N3.frac (-69228565277004555561853555104435477275695264367214188653698450542900185) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-69228565277004555561853555104435477275695264367214188653698450542900185 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174571716586675025850937184798026755680542429468850205910770521675254856899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH3)) = N3.frac (174571716586675025850937184798026755680542429468850205910770521675254856899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174571716586675025850937184798026755680542429468850205910770521675254856899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174571716586675025850937184798026755680542429468850205910770521675254856899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH3)) = q11EdgeS003G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 2 3 q11EdgeS003G033082P08AtanH3 q11EdgeS003G033082P08AtanH2 q11EdgeS003G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f32dd249ccb6785c : q11EdgeS003G033082P08AtanH1 = N3.frac (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanH1_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 1 5 = q11EdgeS003G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH1 = N3.frac (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f32dd249ccb6785c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH2 = N3.frac (174571716586675025850937184798026755680542429468850205910770521675254856899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e55521c58f5272e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3356491741748126275441 : Int) * (174571716586675025850937184798026755680542429468850205910770521675254856899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-585948525065969123046963186624481586260963181485819829898750983426025084818995346985294313117459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH2) = N3.frac (-585948525065969123046963186624481586260963181485819829898750983426025084818995346985294313117459) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-585948525065969123046963186624481586260963181485819829898750983426025084818995346985294313117459 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH2)) = N3.frac (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH2)) = q11EdgeS003G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 1 4 q11EdgeS003G033082P08AtanH2 q11EdgeS003G033082P08AtanH1 q11EdgeS003G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a15028bf9a9e15a : q11EdgeS003G033082P08AtanH0 = N3.frac (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanH0_exact : hsum (-q11EdgeS003G033082P08AtanDown ^ 2) 0 6 = q11EdgeS003G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge8 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (-3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P08AtanH0 = N3.frac (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a15028bf9a9e15a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P08AtanH1 = N3.frac (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f32dd249ccb6785c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3356491741748126275441 : Int) * (351851912401884194472131618331351617323185283007361887211363114307240229668986695406803450031417581 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1180988038295209432316162250355188253606429775094303956773756970586944584026182978933714855984033908552251910306895928221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH1) = N3.frac (-1180988038295209432316162250355188253606429775094303956773756970586944584026182978933714855984033908552251910306895928221) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1180988038295209432316162250355188253606429775094303956773756970586944584026182978933714855984033908552251910306895928221 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH1)) = N3.frac (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P08AtanDown ^ 2)) * q11EdgeS003G033082P08AtanH1)) = q11EdgeS003G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P08AtanDown ^ 2) 0 5 q11EdgeS003G033082P08AtanH1 q11EdgeS003G033082P08AtanH0 q11EdgeS003G033082P08AtanH1_exact hBridge33
theorem q11EdgeS003G033082P08AtanP0_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b437cbb6847dec46 : q11EdgeS003G033082P08AtanP1 = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP1_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP1 = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b437cbb6847dec46
  have hBridge2 : q11EdgeS003G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP0 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3356491741748126275441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3356491741748126275441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP0 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 0 q11EdgeS003G033082P08AtanP0 q11EdgeS003G033082P08AtanP1 q11EdgeS003G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fef31c6e544b9c77 : q11EdgeS003G033082P08AtanP2 = N3.frac (11266036812423370411045308189567222999744481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP2_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP2 = N3.frac (11266036812423370411045308189567222999744481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fef31c6e544b9c77
  have hBridge2 : q11EdgeS003G033082P08AtanP1 = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b437cbb6847dec46
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3356491741748126275441 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11266036812423370411045308189567222999744481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP1 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (11266036812423370411045308189567222999744481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11266036812423370411045308189567222999744481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11266036812423370411045308189567222999744481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP1 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 1 q11EdgeS003G033082P08AtanP1 q11EdgeS003G033082P08AtanP2 q11EdgeS003G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9488ae3395554996 : q11EdgeS003G033082P08AtanP3 = N3.frac (37814359523129427139516844177921297986306496903323730865225591121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP3_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP3 = N3.frac (37814359523129427139516844177921297986306496903323730865225591121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9488ae3395554996
  have hBridge2 : q11EdgeS003G033082P08AtanP2 = N3.frac (11266036812423370411045308189567222999744481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fef31c6e544b9c77
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11266036812423370411045308189567222999744481 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (37814359523129427139516844177921297986306496903323730865225591121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP2 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (37814359523129427139516844177921297986306496903323730865225591121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37814359523129427139516844177921297986306496903323730865225591121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (37814359523129427139516844177921297986306496903323730865225591121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP2 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 2 q11EdgeS003G033082P08AtanP2 q11EdgeS003G033082P08AtanP3 q11EdgeS003G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd42d300b28501ab : q11EdgeS003G033082P08AtanP4 = N3.frac (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP4_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP4 = N3.frac (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd42d300b28501ab
  have hBridge2 : q11EdgeS003G033082P08AtanP3 = N3.frac (37814359523129427139516844177921297986306496903323730865225591121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9488ae3395554996
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37814359523129427139516844177921297986306496903323730865225591121 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP3 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP3 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 3 q11EdgeS003G033082P08AtanP3 q11EdgeS003G033082P08AtanP4 q11EdgeS003G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f2d4086d5e80d94 : q11EdgeS003G033082P08AtanP5 = N3.frac (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP5_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP5 = N3.frac (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f2d4086d5e80d94
  have hBridge2 : q11EdgeS003G033082P08AtanP4 = N3.frac (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd42d300b28501ab
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126923585458878536616075269432047490542148314138771951046980263725148945492591289959361 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP4 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP4 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 4 q11EdgeS003G033082P08AtanP4 q11EdgeS003G033082P08AtanP5 q11EdgeS003G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cb851f359bbe1f6 : q11EdgeS003G033082P08AtanP6 = N3.frac (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanP6_exact : (q11EdgeS003G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P08AtanP6 = N3.frac (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8cb851f359bbe1f6
  have hBridge2 : q11EdgeS003G033082P08AtanP5 = N3.frac (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f2d4086d5e80d94
  have hBridge3 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57935237479 : Int) * (-57935237479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3356491741748126275441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P08AtanDown ^ 2) = (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanDown) := pow_two q11EdgeS003G033082P08AtanDown
  have hBridge10 : (q11EdgeS003G033082P08AtanDown ^ 2) = N3.frac (3356491741748126275441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426017966425788372528990996146418093812004677345789673654902257529922454651673442151472468954475405182353201 : Int) * (3356491741748126275441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P08AtanP5 * (q11EdgeS003G033082P08AtanDown ^ 2)) = N3.frac (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P08AtanP5 * (q11EdgeS003G033082P08AtanDown ^ 2)) = q11EdgeS003G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P08AtanDown ^ 2) 5 q11EdgeS003G033082P08AtanP5 q11EdgeS003G033082P08AtanP6 q11EdgeS003G033082P08AtanP5_exact hBridge19
def q11EdgeS003G033082P08AtanSeries : QI := ⟨((-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153 : Rat) / (6435 * 2 ^ 520)), ((-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G033082P08AtanShifted : QI := ⟨((865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959 : Rat) / (613689422607421875 * 2 ^ 520)), ((173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G033082P08AtanPositive : QI := ⟨((488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Rat) / (122737884521484375 * 2 ^ 520)), ((2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G033082P08AtanValue : QI := ⟨((318801149475 : Rat) / 274877906944), ((637602298951 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d42beba46300912e : q11EdgeS003G033082P08AtanSeries.lo = N3.frac (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbf14be1b3f9944a : q11EdgeS003G033082P08AtanSeries.hi = N3.frac (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanSeries_exact : atser q11EdgeS003G033082P08AtanRatio = q11EdgeS003G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P08AtanRatio q11EdgeS003G033082P08AtanDown q11EdgeS003G033082P08AtanUp q11EdgeS003G033082P08AtanH0 q11EdgeS003G033082P08AtanP6 q11EdgeS003G033082P08AtanSeries
    q11EdgeS003G033082P08AtanDown_exact q11EdgeS003G033082P08AtanUp_exact q11EdgeS003G033082P08AtanH0_exact q11EdgeS003G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08AtanDown = N3.frac (-57935237479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P08AtanUp = N3.frac (-28967618739) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P08AtanH0 = N3.frac (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a15028bf9a9e15a
  have hBridge7 : q11EdgeS003G033082P08AtanP6 = N3.frac (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8cb851f359bbe1f6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57935237479 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57935237478 rfl
  have hBridge11 : q11EdgeS003G033082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-57935237479 : Int) * (1277032701614724542447363827891135689539597937675371334894402624517033628314310208362740735017684192652219818216203113292899 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-73985192836498013129857639226387429932489022693401279496616455439235210937018580375569356258556544965930742024865937534323245249361621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) = N3.frac (-73985192836498013129857639226387429932489022693401279496616455439235210937018580375569356258556544965930742024865937534323245249361621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082P08AtanDown) = N3.frac (57935237479) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57935237479) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57935237479 : Int) * (1429925786144489196300463603901014194353801058581258829662141289755840686905552423018567290329172674434961306368526190683874036641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) = N3.frac (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat)) = N3.frac (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-73985192836498013129857639226387429932489022693401279496616455439235210937018580375569356258556544965930742024865937534323245249361621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) - (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat))) = N3.frac (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-73985192836498013129857639226387429932489022693401279496616455439235210937018580375569356258556544965930742024865937534323245249361621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (82843089997626749394817207129801448158837325275226821115241764957655980123163665271264561991562158974987035424636639948501479728518682468039 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1162753928559726730162649908480910295336027847756355277147290491174621212225032997084579675082437771192451026441987200594466975423463340472557840719927377247543 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) + (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat))) = N3.frac (-1162753928559726730162649908480910295336027847756355277147290491174621212225032997084579675082437771192451026441987200594466975423463340472557840719927377247543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28967618739 : Int) * 1099511627776 - (-57935237479 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G033082P08AtanUp - q11EdgeS003G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1162753928559726730162649908480910295336027847756355277147290491174621212225032997084579675082437771192451026441987200594466975423463340472557840719927377247543 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) + (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P08AtanUp - q11EdgeS003G033082P08AtanDown)) = N3.frac (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082P08AtanSeries.lo = N3.frac (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42beba46300912e
  have hBridge53 : q11EdgeS003G033082P08AtanSeries.hi = N3.frac (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf14be1b3f9944a
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) - (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat))) = q11EdgeS003G033082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082P08AtanDown * q11EdgeS003G033082P08AtanH0) + (((-q11EdgeS003G033082P08AtanDown) * q11EdgeS003G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P08AtanUp - q11EdgeS003G033082P08AtanDown)) = q11EdgeS003G033082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_91a594c9aeb93605 : q11EdgeS003G033082P08AtanShifted.lo = N3.frac (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b1ba29d27b31b1c : q11EdgeS003G033082P08AtanShifted.hi = N3.frac (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanShifted_exact : atanS q11EdgeS003G033082P08AtanReduced = q11EdgeS003G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P08AtanReduced q11EdgeS003G033082P08AtanRatio q11EdgeS003G033082P08AtanIndex q11EdgeS003G033082P08AtanSeries q11EdgeS003G033082P08AtanShifted
    q11EdgeS003G033082P08AtanIndex_exact q11EdgeS003G033082P08AtanRatio_exact q11EdgeS003G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P08AtanSeries.lo = N3.frac (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42beba46300912e
  have hBridge9 : q11EdgeS003G033082P08AtanSeries.hi = N3.frac (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf14be1b3f9944a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1162753928559726812177309006131392196205062906259788954396242513649174116314380305163999997014466389744367398088524585831632045813736889489022771953423020606153 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G033082P08AtanSeries.lo) = N3.frac (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1162753928539638278241366498471969717162308822578863048099241401818842537189843729945274483316963601419237455607573714292700723805131132749061620603981399964983 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G033082P08AtanSeries.hi) = N3.frac (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P08AtanShifted.lo = N3.frac (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a594c9aeb93605
  have hBridge21 : q11EdgeS003G033082P08AtanShifted.hi = N3.frac (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b1ba29d27b31b1c
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G033082P08AtanSeries.lo) = q11EdgeS003G033082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G033082P08AtanSeries.hi) = q11EdgeS003G033082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3cebd5f17101d6e5 : q11EdgeS003G033082P08AtanPositive.lo = N3.frac (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac74d9e104d55f59 : q11EdgeS003G033082P08AtanPositive.hi = N3.frac (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P08AtanPositive_exact : atanP q11EdgeS003G033082P08AtanMagnitude = q11EdgeS003G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P08AtanMagnitude q11EdgeS003G033082P08AtanReduced q11EdgeS003G033082P08AtanShifted q11EdgeS003G033082P08AtanPositive
    q11EdgeS003G033082P08AtanReduced_exact q11EdgeS003G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08AtanMagnitude = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12180126425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12180126424999999999 rfl
  have hInt7 : (1 : Int) * 12180126425000000000 < (27947224150094834639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15767097725094834638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P08AtanShifted.lo = N3.frac (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a594c9aeb93605
  have hBridge24 : q11EdgeS003G033082P08AtanShifted.hi = N3.frac (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b1ba29d27b31b1c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (173150183921722198300195424529002307083407659196743683834627239950843391925326220704570276092872809066334401850923918479634111194468310791130026642220040163745427974833160933 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P08AtanShifted.hi) = N3.frac (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (865750919606695199611974323216940254384408486651636596875699912836669479589012155406677159531395453005237465823835452615305911646083099976091608950976880340036329009142509959 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P08AtanShifted.lo) = N3.frac (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P08AtanPositive.lo = N3.frac (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cebd5f17101d6e5
  have hBridge46 : q11EdgeS003G033082P08AtanPositive.hi = N3.frac (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac74d9e104d55f59
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P08AtanShifted.hi) = q11EdgeS003G033082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P08AtanShifted.lo) = q11EdgeS003G033082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P08AtanValue_exact : atanI q11EdgeS003G033082P08AtanArgument = q11EdgeS003G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P08AtanArgument q11EdgeS003G033082P08AtanMagnitude q11EdgeS003G033082P08AtanPositive q11EdgeS003G033082P08AtanValue
    q11EdgeS003G033082P08AtanMagnitude_exact q11EdgeS003G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08AtanArgument = N3.frac (27947224150094834639) (12180126425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12180126425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12180126424999999999 rfl
  have hInt7 : (0 : Int) * 12180126425000000000 ≤ (27947224150094834639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27947224150094834639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P08AtanPositive.lo = N3.frac (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cebd5f17101d6e5
  have hBridge10 : q11EdgeS003G033082P08AtanPositive.hi = N3.frac (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac74d9e104d55f59
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1275204597900 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179053549512531496295349548101317331061219761755903205038228490280767063842436293306368884056773835549263998982968071322657608644989486835232044071081917942011596069475975168 rfl
  have hInt13 : (488603329748577713984746536267151934543147564058454217819309397954088526765665255084247036698552543833284936034729027074943866390095463363358652557168958240354141160371010843 : Int) * 1099511627776 < ((1275204597900 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242231821723701962375347965880394679829062069569839233368271108793205355754845321907107976825570029476055117264248909816228652272465963250731337429670773257988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P08AtanPositive.lo) = N3.frac (1275204597900) 1099511627776 := root129_rdn_cert (1275204597900 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1275204597902 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 895276361319220207856943696296708548376206729955948076029781143564593423564249734729820226794748180547976600724076150333255077430386299677763786274603027400714298463119998975 rfl
  have hInt17 : (2443016648744804361823267615044736790215135067473895711666240322471133674826107713514258714915663351873196145126487871783216954182916195324823943568904497932610601204397166201 : Int) * 1099511627776 ≤ (1275204597902 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1211150494861947085496543873611851506075202426672764116002716851805268674422158341337564077616971144578618980512008755361176227156890950752053121229160428599285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS003G033082P08AtanPositive.hi) = N3.frac (1275204597902) 1099511627776 := root129_rup_cert (1275204597902 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P08AtanValue.lo = N3.frac (318801149475) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G033082P08AtanValue.hi = N3.frac (637602298951) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275204597900 : Int) * 274877906944 = (318801149475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P08AtanPositive.lo) = q11EdgeS003G033082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1275204597902 : Int) * 549755813888 = (637602298951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P08AtanPositive.hi) = q11EdgeS003G033082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P08 : EV := ⟨⟨((-207147235253 : Rat) / 549755813888), ((-414294470491 : Rat) / 1099511627776)⟩, ⟨((298274290863 : Rat) / 2199023255552), ((298274290887 : Rat) / 2199023255552)⟩, ⟨((318801149475 : Rat) / 274877906944), ((637602298951 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G033082P08AtU_exact : edge q11EdgeS003G033082P08U q11EdgeS003G033082Y = q11EdgeS003G033082P08 := by
  refine q11Edge082_exact q11EdgeS003G033082P08U q11EdgeS003G033082Y q11EdgeS003G033082P08LogArgument q11EdgeS003G033082P08AtanArgument q11EdgeS003G033082P08LogValue q11EdgeS003G033082P08AtanValue q11EdgeS003G033082P08
    q11EdgeS003G033082P08LogArgument_exact q11EdgeS003G033082P08AtanArgument_exact q11EdgeS003G033082P08LogValue_exact q11EdgeS003G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P08U = N3.frac (1369413983354646897311) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (1369413983354646897311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1369413983354646897311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P08LogValue.lo = N3.frac (298274290863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082P08LogValue.hi = N3.frac (298274290887) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (298274290863 : Int) * (2199023255552 : Int) = (298274290863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) = N3.frac (298274290863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (298274290887 : Int) * (2199023255552 : Int) = (298274290887 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) = N3.frac (298274290887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P08AtanValue.lo = N3.frac (318801149475) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G033082P08AtanValue.hi = N3.frac (637602298951) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((298274290863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1900748964689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1900748964689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1369413983354646897311 : Int) * (-1900748964689 : Int) * (2868272656088655936071810416640000 : Int) = (-2602912211091984569181049348051279 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2602912211091984569181049348051279) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (318801149475 : Int) * (1120419006284631225028050944 : Int) = (594590240459375926458984375 : Int) * 260867878395279689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.lo) = N3.frac (594590240459375926458984375) (1120419006284631225028050944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2602912211091984569181049348051279 : Int) * 1120419006284631225028050944 + (594590240459375926458984375 : Int) * 2868272656088655936071810416640000) * (2868272656088655936071810416640000 : Int) = (-1080761195515982197446049348051279 : Int) * 2868272656088655936071810416640000 * 1120419006284631225028050944 := rfl
  have hBridge57 : ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.lo)) = N3.frac (-1080761195515982197446049348051279) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((298274290887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1900748964665 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1900748964665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1369413983354646897311 : Int) * (-1900748964665 : Int) * (573654531217731187214362083328000 : Int) = (-520582442211823726716107564503163 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (-520582442211823726716107564503163) (573654531217731187214362083328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (637602298951 : Int) * (2240838012569262450056101888 : Int) = (1189180480920616934776796875 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.hi) = N3.frac (1189180480920616934776796875) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-520582442211823726716107564503163 : Int) * 2240838012569262450056101888 + (1189180480920616934776796875 : Int) * 573654531217731187214362083328000) * (573654531217731187214362083328000 : Int) = (-216152239096145791413247564503163 : Int) * 573654531217731187214362083328000 * 2240838012569262450056101888 := rfl
  have hBridge77 : ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.hi)) = N3.frac (-216152239096145791413247564503163) (573654531217731187214362083328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2868272656088655936071810416640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-414294470506 : Int) * 2868272656088655936071810416640000 ≤ (-1080761195515982197446049348051279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2174569890741333538398704811114496 rfl
  have hInt80 : (-1080761195515982197446049348051279 : Int) * 1099511627776 < ((-414294470506 : Int)+1) * 2868272656088655936071810416640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693702765347322397673105605525503 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.lo))) = N3.frac (-414294470506) 1099511627776 := root129_rdn_cert (-414294470506 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (573654531217731187214362083328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-414294470491 : Int)-1) * 573654531217731187214362083328000 < (-216152239096145791413247564503163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156020083977066672595434326720511 rfl
  have hInt84 : (-216152239096145791413247564503163 : Int) * 1099511627776 ≤ (-414294470491 : Int) * 573654531217731187214362083328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417634447240664514618927756607488 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.hi))) = N3.frac (-414294470491) 1099511627776 := root129_rup_cert (-414294470491 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P08.g.lo = N3.frac (-207147235253) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-414294470506 : Int) * 549755813888 = (-207147235253 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.lo))) = q11EdgeS003G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P08.g.hi = N3.frac (-414294470491) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-414294470491 : Int) * 1099511627776 = (-414294470491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P08AtanValue.hi))) = q11EdgeS003G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P08.l.lo = N3.frac (298274290863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (298274290863 : Int) * 2199023255552 = (298274290863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.lo) = q11EdgeS003G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P08.l.hi = N3.frac (298274290887) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (298274290887 : Int) * 2199023255552 = (298274290887 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P08LogValue.hi) = q11EdgeS003G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P08.a.lo = N3.frac (318801149475) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (318801149475 : Int) * 274877906944 = (318801149475 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G033082P08AtanValue.lo = q11EdgeS003G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P08.a.hi = N3.frac (637602298951) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (637602298951 : Int) * 549755813888 = (637602298951 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G033082P08AtanValue.hi = q11EdgeS003G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P08_exact : edge (q11EdgeS003G033082X - pinnedEdge 8) q11EdgeS003G033082Y = q11EdgeS003G033082P08 := by
  rw [q11EdgeS003G033082P08U_exact]
  exact q11EdgeS003G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
